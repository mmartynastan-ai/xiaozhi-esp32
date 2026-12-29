#include "wifi_board.h"
#include "codecs/es8311_audio_codec.h"
#include "display/lcd_display.h"
#include "application.h"
#include "button.h"
#include "config.h"
#include "i2c_device.h"
#include "assets/lang_config.h"
#include "backlight.h"
#include "settings.h"
#include "mcp_server.h"
#include <driver/i2c_master.h>
#include <driver/rmt_tx.h>
#include <driver/rmt_rx.h>
#include <esp_lcd_panel_vendor.h>
#include <esp_lcd_panel_io.h>
#include <esp_lcd_panel_ops.h>
#include <driver/spi_common.h>
#include <esp_log.h>
#include <nvs.h>
#include <wifi_manager.h>
#include <freertos/FreeRTOS.h>
#include <freertos/task.h>
#include <freertos/queue.h>
#include <vector>
#include <cstring>
#include "M5PM1.h"

#define TAG "M5StackStickS3"

class Sticks3AudioCodec : public Es8311AudioCodec {
public:
    Sticks3AudioCodec(void* i2c_master_handle, i2c_port_t i2c_port, int input_sample_rate, int output_sample_rate,
        gpio_num_t mclk, gpio_num_t bclk, gpio_num_t ws, gpio_num_t dout, gpio_num_t din,
        gpio_num_t pa_pin, uint8_t es8311_addr, bool use_mclk = true, bool pa_inverted = false)
        : Es8311AudioCodec(i2c_master_handle, i2c_port, input_sample_rate, output_sample_rate,
                          mclk, bclk, ws, dout, din, pa_pin, es8311_addr, use_mclk, pa_inverted) {}

    virtual void SetOutputVolume(int volume) override {
        if (volume > 100) volume = 100;
        if (volume < 0) volume = 0;

        int scaled_volume = (int)(volume * 0.92f + 0.5f);
        Es8311AudioCodec::SetOutputVolume(scaled_volume);
        output_volume_ = volume;

        Settings settings("audio", true);
        settings.SetInt("output_volume", volume);
    }
};

class M5StackStickS3Board : public WifiBoard {
private:
    Button boot_button_;
    Button user_button_;
    LcdDisplay* display_;
    i2c_master_bus_handle_t i2c_bus_;
    M5PM1* pmic_;
    rmt_channel_handle_t ir_tx_chan_ = nullptr;
    rmt_encoder_handle_t ir_copy_encoder_ = nullptr;

    void InitializeI2c() {
        i2c_master_bus_config_t i2c_bus_cfg = {
            .i2c_port = I2C_NUM_0,
            .sda_io_num = AUDIO_CODEC_I2C_SDA_PIN,
            .scl_io_num = AUDIO_CODEC_I2C_SCL_PIN,
            .clk_source = I2C_CLK_SRC_DEFAULT,
            .glitch_ignore_cnt = 7,
            .intr_priority = 0,
            .trans_queue_depth = 0,
            .flags = {
                .enable_internal_pullup = 1,
            },
        };
        ESP_ERROR_CHECK(i2c_new_master_bus(&i2c_bus_cfg, &i2c_bus_));
    }

    void InitializePm1() {
        ESP_LOGI(TAG, "M5Stack PMIC Init.");
        pmic_ = new M5PM1();
        pmic_->begin(i2c_bus_, M5PM1_DEFAULT_ADDR);
        pmic_->setChargeEnable(true);
        pmic_->setBoostEnable(false);
        pmic_->pinMode(0, INPUT);
        pmic_->pinMode(2, OUTPUT);
        pmic_->gpioSetDrive(M5PM1_GPIO_NUM_2, M5PM1_GPIO_DRIVE_PUSHPULL);
        pmic_->digitalWrite(2, HIGH);
        vTaskDelay(pdMS_TO_TICKS(100));
        pmic_->pinMode(3, OUTPUT);
        pmic_->gpioSetDrive(M5PM1_GPIO_NUM_3, M5PM1_GPIO_DRIVE_PUSHPULL);
        pmic_->digitalWrite(3, HIGH);
        pmic_->setDoubleOffDisable(false);
        vTaskDelay(pdMS_TO_TICKS(20));
    }
    void InitializeIrTx() {
        rmt_tx_channel_config_t tx_cfg = {
            .gpio_num = IR_TX_GPIO,
            .clk_src = RMT_CLK_SRC_DEFAULT,
            .resolution_hz = 1000000,
            .mem_block_symbols = 128,
            .trans_queue_depth = 4,
            .flags = { .invert_out = false, .with_dma = false },
        };
        if (rmt_new_tx_channel(&tx_cfg, &ir_tx_chan_) == ESP_OK) {
            rmt_carrier_config_t carrier_cfg = {
                .frequency_hz = 38000,
                .duty_cycle = 0.33f,
                .flags = { .polarity_active_low = false },
            };
            rmt_apply_carrier(ir_tx_chan_, &carrier_cfg);
            rmt_copy_encoder_config_t copy_cfg = {};
            rmt_new_copy_encoder(&copy_cfg, &ir_copy_encoder_);
            rmt_enable(ir_tx_chan_);
            ESP_LOGI(TAG, "IR TX initialized on GPIO %d", IR_TX_GPIO);
        }
    }

    bool SendRawIr(const std::vector<rmt_symbol_word_t>& symbols) {
        if (!ir_tx_chan_ || !ir_copy_encoder_ || symbols.empty()) return false;
        rmt_transmit_config_t tx_config = { .loop_count = 0 };
        if (rmt_transmit(ir_tx_chan_, ir_copy_encoder_, symbols.data(),
                         symbols.size() * sizeof(rmt_symbol_word_t), &tx_config) != ESP_OK) {
            return false;
        }
        rmt_tx_wait_all_done(ir_tx_chan_, pdMS_TO_TICKS(500));
        return true;
    }

    bool SendNecIr(uint16_t addr, uint16_t cmd) {
        std::vector<rmt_symbol_word_t> syms;
        syms.reserve(34);
        syms.push_back({.duration0 = 9000, .level0 = 1, .duration1 = 4500, .level1 = 0});
        uint32_t frame = ((uint32_t)addr) | ((uint32_t)cmd << 16);
        for (int i = 0; i < 32; i++) {
            uint16_t low_dur = (frame & (1UL << i)) ? 1690 : 560;
            syms.push_back({.duration0 = 560, .level0 = 1, .duration1 = low_dur, .level1 = 0});
        }
        syms.push_back({.duration0 = 560, .level0 = 1, .duration1 = 0, .level1 = 0});
        return SendRawIr(syms);
    }

    bool LearnAndSaveIr(const std::string& button_name) {
        rmt_rx_channel_config_t rx_cfg = {
            .gpio_num = IR_RX_GPIO,
            .clk_src = RMT_CLK_SRC_DEFAULT,
            .resolution_hz = 1000000,
            .mem_block_symbols = 256,
            .flags = { .invert_in = false, .with_dma = false },
        };
        rmt_channel_handle_t rx_chan = nullptr;
        if (rmt_new_rx_channel(&rx_cfg, &rx_chan) != ESP_OK) return false;

        QueueHandle_t rx_queue = xQueueCreate(1, sizeof(rmt_rx_done_event_data_t));
        auto rx_cb = [](rmt_channel_handle_t ch, const rmt_rx_done_event_data_t* edata, void* user_ctx) -> bool {
            BaseType_t wake = pdFALSE;
            xQueueSendFromISR((QueueHandle_t)user_ctx, edata, &wake);
            return wake == pdTRUE;
        };
        rmt_rx_event_callbacks_t cbs = { .on_recv_done = rx_cb };
        rmt_rx_register_event_callbacks(rx_chan, &cbs, rx_queue);
        rmt_enable(rx_chan);

        std::vector<rmt_symbol_word_t> rx_buf(256);
        rmt_receive_config_t recv_cfg = {
            .signal_range_min_ns = 1250,
            .signal_range_max_ns = 12000000,
        };
        rmt_receive(rx_chan, rx_buf.data(), rx_buf.size() * sizeof(rmt_symbol_word_t), &recv_cfg);

        rmt_rx_done_event_data_t rx_data;
        bool received = (xQueueReceive(rx_queue, &rx_data, pdMS_TO_TICKS(8000)) == pdTRUE);

        rmt_disable(rx_chan);
        rmt_del_channel(rx_chan);
        vQueueDelete(rx_queue);

        if (!received || rx_data.num_symbols < 6) return false;

        for (size_t i = 0; i < rx_data.num_symbols; i++) {
            rx_buf[i].level0 = !rx_buf[i].level0;
            rx_buf[i].level1 = !rx_buf[i].level1;
        }

        nvs_handle_t nvs;
        if (nvs_open("ir_codes", NVS_READWRITE, &nvs) != ESP_OK) return false;
        std::string key = button_name.substr(0, 15);
        esp_err_t err = nvs_set_blob(nvs, key.c_str(), rx_buf.data(),
                                     rx_data.num_symbols * sizeof(rmt_symbol_word_t));
        nvs_commit(nvs);
        nvs_close(nvs);
        return err == ESP_OK;
    }

    bool SendSavedIr(const std::string& button_name) {
        nvs_handle_t nvs;
        if (nvs_open("ir_codes", NVS_READONLY, &nvs) != ESP_OK) return false;
        std::string key = button_name.substr(0, 15);
        size_t blob_size = 0;
        if (nvs_get_blob(nvs, key.c_str(), nullptr, &blob_size) != ESP_OK || blob_size == 0) {
            nvs_close(nvs);
            return false;
        }
        std::vector<rmt_symbol_word_t> syms(blob_size / sizeof(rmt_symbol_word_t));
        nvs_get_blob(nvs, key.c_str(), syms.data(), &blob_size);
        nvs_close(nvs);
        return SendRawIr(syms);
    }
    void InitializeTools() {
        auto& mcp = McpServer::GetInstance();

        mcp.AddTool("self.ir.learn",
            "Zapisz przycisk z dowolnego domowego pilota (TV, klimatyzacja, dekoder). "
            "Nazwy np.: tv_power, tv_vol_up, tv_vol_down, tv_ch_up, tv_ch_down, ac_on, ac_off, ac_cooler, ac_warmer. "
            "Po wywolaniu uzytkownik ma 8 sekund na nacisniecie przycisku na pilocie w strone urzadzenia.",
            PropertyList({
                Property("button_name", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string name = props["button_name"].value<std::string>();
                if (display_) display_->ShowNotification("Skieruj pilot i kliknij...", 8000);
                bool ok = LearnAndSaveIr(name);
                if (display_) display_->ShowNotification(ok ? "Zapisano pilot!" : "Nie wykryto IR", 2500);
                return ok ? ("Zapisano kod podczerwieni dla przycisku: " + name)
                          : "Nie udalo sie odebrac sygnalu z pilota w ciagu 8 sekund. Sprobuj ponownie blizej urzadzenia.";
            });

        mcp.AddTool("self.ir.send",
            "Wyslij sygnal podczerwieni IR do telewizora lub klimatyzacji. "
            "Uzyj zapisanej nazwy przycisku (np. tv_power, tv_vol_up, tv_vol_down, tv_ch_up, tv_ch_down, ac_on, ac_off, ac_cooler, ac_warmer).",
            PropertyList({
                Property("button_name", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string name = props["button_name"].value<std::string>();
                if (SendSavedIr(name)) {
                    return "Wyslano zapisany sygnal podczerwieni: " + name;
                }
                if (name == "tv_power")   { SendNecIr(0xFB04, 0xF708); return "Wyslano kod wlacz/wylacz TV (NEC)."; }
                if (name == "tv_vol_up")  { SendNecIr(0xFB04, 0xFD02); return "Podglosniono TV (NEC)."; }
                if (name == "tv_vol_down"){ SendNecIr(0xFB04, 0xFC03); return "Sciszono TV (NEC)."; }
                if (name == "tv_ch_up")   { SendNecIr(0xFB04, 0xFF00); return "Przelaczono kanal w gore (NEC)."; }
                if (name == "tv_ch_down") { SendNecIr(0xFB04, 0xFE01); return "Przelaczono kanal w dol (NEC)."; }
                return "Przycisk " + name + " nie jest jeszcze nauczony. Powiedz: Naucz sie przycisku " + name;
            });

        mcp.AddTool("self.device.find_me",
            "Uruchamia glosny sygnal dzwiekowy i blyskanie ekranu, aby znalezc zagubione urzadzenie w pokoju.",
            PropertyList(),
            [this](const PropertyList& props) -> ReturnValue {
                auto& app = Application::GetInstance();
                app.Schedule([this, &app]() {
                    if (display_) display_->ShowNotification("TUTAJ JESTEM!", 5000);
                    for (int i = 0; i < 4; i++) {
                        GetBacklight()->SetBrightness(100);
                        app.PlaySound(Lang::Sounds::OGG_POPUP);
                        vTaskDelay(pdMS_TO_TICKS(350));
                        GetBacklight()->SetBrightness(15);
                        vTaskDelay(pdMS_TO_TICKS(250));
                    }
                    GetBacklight()->SetBrightness(70);
                });
                return "Uruchomiono sygnal lokalizacyjny!";
            });
    }

    void InitializeSpi() {
        ESP_LOGI(TAG, "Initialize SPI bus");
        spi_bus_config_t buscfg = {};
        buscfg.mosi_io_num = DISPLAY_MOSI_PIN;
        buscfg.miso_io_num = GPIO_NUM_NC;
        buscfg.sclk_io_num = DISPLAY_CLK_PIN;
        buscfg.quadwp_io_num = GPIO_NUM_NC;
        buscfg.quadhd_io_num = GPIO_NUM_NC;
        buscfg.max_transfer_sz = DISPLAY_WIDTH * DISPLAY_HEIGHT * sizeof(uint16_t);
        ESP_ERROR_CHECK(spi_bus_initialize(SPI3_HOST, &buscfg, SPI_DMA_CH_AUTO));
    }

    void InitializeLcdDisplay() {
        ESP_LOGI(TAG, "Initialize LCD Display");
        esp_lcd_panel_io_handle_t panel_io = nullptr;
        esp_lcd_panel_handle_t panel = nullptr;

        esp_lcd_panel_io_spi_config_t io_config = {};
        io_config.cs_gpio_num = DISPLAY_CS_PIN;
        io_config.dc_gpio_num = DISPLAY_DC_PIN;
        io_config.spi_mode = DISPLAY_SPI_MODE;
        io_config.pclk_hz = 40 * 1000 * 1000;
        io_config.trans_queue_depth = 10;
        io_config.lcd_cmd_bits = 8;
        io_config.lcd_param_bits = 8;
        ESP_ERROR_CHECK(esp_lcd_new_panel_io_spi(SPI3_HOST, &io_config, &panel_io));

        esp_lcd_panel_dev_config_t panel_config = {};
        panel_config.reset_gpio_num = DISPLAY_RST_PIN;
        panel_config.rgb_ele_order = DISPLAY_RGB_ORDER;
        panel_config.bits_per_pixel = 16;
        ESP_ERROR_CHECK(esp_lcd_new_panel_st7789(panel_io, &panel_config, &panel));

        esp_lcd_panel_reset(panel);
        esp_lcd_panel_init(panel);
        esp_lcd_panel_set_gap(panel, 0, 0);
        esp_lcd_panel_invert_color(panel, DISPLAY_INVERT_COLOR);
        esp_lcd_panel_swap_xy(panel, DISPLAY_SWAP_XY);
        esp_lcd_panel_mirror(panel, DISPLAY_MIRROR_X, DISPLAY_MIRROR_Y);
        esp_lcd_panel_disp_on_off(panel, true);

        display_ = new SpiLcdDisplay(panel_io, panel,
                                     DISPLAY_WIDTH, DISPLAY_HEIGHT, DISPLAY_OFFSET_X, DISPLAY_OFFSET_Y,
                                     DISPLAY_MIRROR_X, DISPLAY_MIRROR_Y, DISPLAY_SWAP_XY);
    }

    void InitializeButtons() {
        boot_button_.OnClick([this]() {
            auto& app = Application::GetInstance();
            if (app.GetDeviceState() == kDeviceStateStarting && !WifiManager::GetInstance().IsConnected()) {
                EnterWifiConfigMode();
            }
            app.ToggleChatState();
        });

        user_button_.OnClick([this]() {
            AudioCodec* codec = GetAudioCodec();
            if (codec) {
                codec->SetOutputVolume(80);
                codec->AudioCodec::SetOutputVolume(80);
            }
        });
    }

public:
    M5StackStickS3Board() :
        boot_button_(BOOT_BUTTON_GPIO),
        user_button_(USER_BUTTON_GPIO),
        display_(nullptr),
        i2c_bus_(nullptr),
        pmic_(nullptr) {
        InitializeI2c();
        InitializePm1();
        InitializeIrTx();
        InitializeSpi();
        InitializeLcdDisplay();
        InitializeButtons();
        InitializeTools();
        GetBacklight()->SetBrightness(70);
    }

    virtual AudioCodec* GetAudioCodec() override {
        static Sticks3AudioCodec audio_codec(
            i2c_bus_,
            I2C_NUM_0,
            AUDIO_INPUT_SAMPLE_RATE,
            AUDIO_OUTPUT_SAMPLE_RATE,
            AUDIO_I2S_GPIO_MCLK,
            AUDIO_I2S_GPIO_BCLK,
            AUDIO_I2S_GPIO_WS,
            AUDIO_I2S_GPIO_DOUT,
            AUDIO_I2S_GPIO_DIN,
            AUDIO_CODEC_GPIO_PA,
            AUDIO_CODEC_ES8311_ADDR,
            false);
        return &audio_codec;
    }

    virtual Display* GetDisplay() override {
        return display_;
    }

    virtual Backlight* GetBacklight() override {
        static PwmBacklight backlight(DISPLAY_BACKLIGHT_PIN, DISPLAY_BACKLIGHT_OUTPUT_INVERT);
        return &backlight;
    }

    virtual bool GetBatteryLevel(int &level, bool& charging, bool& discharging) override {
        if (!pmic_) return false;
        uint16_t voltage_mv = 0;
        if (pmic_->readVbat(&voltage_mv) != M5PM1_OK) return false;
        int pm1_g0_level = pmic_->digitalRead(0);
        if (pm1_g0_level < 0) return false;
        charging = (pm1_g0_level == 0);
        discharging = !charging;

        const int BATTERY_MIN_VOLTAGE = 3000;
        const int BATTERY_MAX_VOLTAGE = 4200;
        if (voltage_mv < BATTERY_MIN_VOLTAGE) level = 0;
        else if (voltage_mv > BATTERY_MAX_VOLTAGE) level = 100;
        else level = ((voltage_mv - BATTERY_MIN_VOLTAGE) * 100) / (BATTERY_MAX_VOLTAGE - BATTERY_MIN_VOLTAGE);
        return true;
    }
};

DECLARE_BOARD(M5StackStickS3Board);
