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
#include <esp_lcd_panel_vendor.h>
#include <esp_lcd_panel_io.h>
#include <esp_lcd_panel_ops.h>
#include <driver/spi_common.h>
#include <esp_log.h>
#include <esp_timer.h>
#include <esp_wifi.h>
#include <esp_http_client.h>
#include <esp_crt_bundle.h>
#include <nvs.h>
#include <lvgl.h>
#include "nimble/nimble_port.h"
#include "nimble/nimble_port_freertos.h"
#include "host/ble_hs.h"
#include "host/util/util.h"
#include "services/gap/ble_svc_gap.h"
#include "services/gatt/ble_svc_gatt.h"
#include "services/dis/ble_svc_dis.h"
#include <freertos/FreeRTOS.h>
#include <freertos/task.h>
#include <vector>
#include <utility>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cctype>
#include "M5PM1.h"

#define TAG "M5StackStickS3"
static uint16_t s_ble_conn_handle = BLE_HS_CONN_HANDLE_NONE;
static uint16_t s_hid_consumer_handle = 0;
static uint16_t s_hid_kbd_handle = 0;
static uint16_t s_hid_mouse_handle = 0;
static char s_peer_addr_str[32] = "";
static char s_peer_device_name[48] = "Smartfon / Tablet";
static bool s_silent_mode_global = false;

static const ble_uuid16_t UUID_HID_SVC       = BLE_UUID16_INIT(0x1812);
static const ble_uuid16_t UUID_HID_INFO      = BLE_UUID16_INIT(0x2A4A);
static const ble_uuid16_t UUID_HID_MAP       = BLE_UUID16_INIT(0x2A4B);
static const ble_uuid16_t UUID_HID_PROTO     = BLE_UUID16_INIT(0x2A4E);
static const ble_uuid16_t UUID_HID_REPORT    = BLE_UUID16_INIT(0x2A4D);
static const ble_uuid16_t UUID_REPORT_REF    = BLE_UUID16_INIT(0x2908);
static const ble_uuid16_t UUID_GAP_DEV_NAME  = BLE_UUID16_INIT(0x2A00);

static const uint8_t s_hid_report_map[] = {
    0x05, 0x0C, 0x09, 0x01, 0xA1, 0x01, 0x85, 0x01,
    0x15, 0x00, 0x26, 0xFF, 0x03, 0x19, 0x00, 0x2A, 0xFF, 0x03,
    0x75, 0x10, 0x95, 0x01, 0x81, 0x00, 0xC0,
    0x05, 0x01, 0x09, 0x06, 0xA1, 0x01, 0x85, 0x02,
    0x05, 0x07, 0x19, 0xE0, 0x29, 0xE7, 0x15, 0x00, 0x25, 0x01,
    0x75, 0x01, 0x95, 0x08, 0x81, 0x02, 0x95, 0x01, 0x75, 0x08, 0x81, 0x01,
    0x95, 0x06, 0x75, 0x08, 0x15, 0x00, 0x25, 0x65, 0x05, 0x07,
    0x19, 0x00, 0x29, 0x65, 0x81, 0x00, 0xC0,
    0x05, 0x01, 0x09, 0x02, 0xA1, 0x01, 0x85, 0x03,
    0x09, 0x01, 0xA1, 0x00,
    0x05, 0x09, 0x19, 0x01, 0x29, 0x03, 0x15, 0x00, 0x25, 0x01,
    0x95, 0x03, 0x75, 0x01, 0x81, 0x02, 0x95, 0x01, 0x75, 0x05, 0x81, 0x01,
    0x05, 0x01, 0x09, 0x30, 0x09, 0x31, 0x09, 0x38,
    0x15, 0x81, 0x25, 0x7F, 0x75, 0x08, 0x95, 0x03, 0x81, 0x06,
    0xC0, 0xC0
};

static const uint8_t s_hid_info[] = { 0x11, 0x01, 0x00, 0x01 };
static uint8_t s_hid_protocol_mode = 1;

static int HidChrAccessCb(uint16_t conn_handle, uint16_t attr_handle, struct ble_gatt_access_ctxt* ctxt, void* arg) {
    int id = (int)(intptr_t)arg;
    if (id == 1) return os_mbuf_append(ctxt->om, s_hid_info, sizeof(s_hid_info)) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
    if (id == 2) return os_mbuf_append(ctxt->om, s_hid_report_map, sizeof(s_hid_report_map)) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
    if (id == 3) {
        if (ctxt->op == BLE_GATT_ACCESS_OP_READ_CHR) return os_mbuf_append(ctxt->om, &s_hid_protocol_mode, 1) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES;
        return 0;
    }
    if (id == 4) { static const uint8_t ref[] = {1, 1}; return os_mbuf_append(ctxt->om, ref, 2) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES; }
    if (id == 5) { static const uint8_t ref[] = {2, 1}; return os_mbuf_append(ctxt->om, ref, 2) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES; }
    if (id == 6) { static const uint8_t ref[] = {3, 1}; return os_mbuf_append(ctxt->om, ref, 2) == 0 ? 0 : BLE_ATT_ERR_INSUFFICIENT_RES; }
    return 0;
}

static const struct ble_gatt_dsc_def s_dsc_consumer[] = {
    { .uuid = &UUID_REPORT_REF.u, .att_flags = BLE_ATT_F_READ, .access_cb = HidChrAccessCb, .arg = (void*)4 }, { 0 }
};
static const struct ble_gatt_dsc_def s_dsc_kbd[] = {
    { .uuid = &UUID_REPORT_REF.u, .att_flags = BLE_ATT_F_READ, .access_cb = HidChrAccessCb, .arg = (void*)5 }, { 0 }
};
static const struct ble_gatt_dsc_def s_dsc_mouse[] = {
    { .uuid = &UUID_REPORT_REF.u, .att_flags = BLE_ATT_F_READ, .access_cb = HidChrAccessCb, .arg = (void*)6 }, { 0 }
};

static const struct ble_gatt_chr_def s_hid_chrs[] = {
    { .uuid = &UUID_HID_INFO.u,   .access_cb = HidChrAccessCb, .arg = (void*)1, .flags = BLE_GATT_CHR_F_READ },
    { .uuid = &UUID_HID_MAP.u,    .access_cb = HidChrAccessCb, .arg = (void*)2, .flags = BLE_GATT_CHR_F_READ },
    { .uuid = &UUID_HID_PROTO.u,  .access_cb = HidChrAccessCb, .arg = (void*)3, .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_WRITE_NO_RSP },
    { .uuid = &UUID_HID_REPORT.u, .access_cb = HidChrAccessCb, .arg = (void*)0, .descriptors = (struct ble_gatt_dsc_def*)s_dsc_consumer, .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_NOTIFY, .val_handle = &s_hid_consumer_handle },
    { .uuid = &UUID_HID_REPORT.u, .access_cb = HidChrAccessCb, .arg = (void*)0, .descriptors = (struct ble_gatt_dsc_def*)s_dsc_kbd,      .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_NOTIFY, .val_handle = &s_hid_kbd_handle },
    { .uuid = &UUID_HID_REPORT.u, .access_cb = HidChrAccessCb, .arg = (void*)0, .descriptors = (struct ble_gatt_dsc_def*)s_dsc_mouse,    .flags = BLE_GATT_CHR_F_READ | BLE_GATT_CHR_F_NOTIFY, .val_handle = &s_hid_mouse_handle },
    { 0 }
};

static const struct ble_gatt_svc_def s_hid_gatt_svcs[] = {
    { .type = BLE_GATT_SVC_TYPE_PRIMARY, .uuid = &UUID_HID_SVC.u, .characteristics = s_hid_chrs }, { 0 }
};
static int PeerNameReadCb(uint16_t conn_handle, const struct ble_gatt_error* error, struct ble_gatt_attr* attr, void* arg) {
    if (error->status == 0 && attr && attr->om) {
        int len = OS_MBUF_PKTLEN(attr->om);
        if (len > 0) {
            if (len >= (int)sizeof(s_peer_device_name)) len = sizeof(s_peer_device_name) - 1;
            os_mbuf_copydata(attr->om, 0, len, s_peer_device_name);
            s_peer_device_name[len] = '\0';
        }
    }
    return 0;
}

static int BleGapEventCb(struct ble_gap_event* event, void* arg);

static void BleStartAdvertise() {
    struct ble_hs_adv_fields fields = {};
    fields.flags = BLE_HS_ADV_F_DISC_GEN | BLE_HS_ADV_F_BREDR_UNSUP;
    fields.appearance = 0x03C2;
    fields.appearance_is_present = 1;
    fields.uuids16 = (ble_uuid16_t*)&UUID_HID_SVC;
    fields.num_uuids16 = 1;
    fields.uuids16_is_complete = 1;
    ble_gap_adv_set_fields(&fields);

    struct ble_hs_adv_fields rsp_fields = {};
    const char* name = "Nieswiszczuk";
    rsp_fields.name = (uint8_t*)name;
    rsp_fields.name_len = strlen(name);
    rsp_fields.name_is_complete = 1;
    ble_gap_adv_rsp_set_fields(&rsp_fields);

    struct ble_gap_adv_params adv_params = {};
    adv_params.conn_mode = BLE_GAP_CONN_MODE_UND;
    adv_params.disc_mode = BLE_GAP_DISC_MODE_GEN;
    ble_gap_adv_start(BLE_OWN_ADDR_PUBLIC, nullptr, BLE_HS_FOREVER, &adv_params, BleGapEventCb, nullptr);
}

static int BleGapEventCb(struct ble_gap_event* event, void* arg) {
    if (event->type == BLE_GAP_EVENT_CONNECT) {
        if (event->connect.status == 0) {
            s_ble_conn_handle = event->connect.conn_handle;
            struct ble_gap_conn_desc desc;
            if (ble_gap_conn_find(s_ble_conn_handle, &desc) == 0) {
                const uint8_t* a = desc.peer_ota_addr.val;
                snprintf(s_peer_addr_str, sizeof(s_peer_addr_str), "%02X:%02X:%02X:%02X:%02X:%02X", a[5], a[4], a[3], a[2], a[1], a[0]);
            }
            ble_gap_security_initiate(s_ble_conn_handle);
            ble_gattc_read_by_uuid(s_ble_conn_handle, 1, 0xFFFF, &UUID_GAP_DEV_NAME.u, PeerNameReadCb, nullptr);
        } else {
            BleStartAdvertise();
        }
    } else if (event->type == BLE_GAP_EVENT_DISCONNECT) {
        s_ble_conn_handle = BLE_HS_CONN_HANDLE_NONE;
        s_peer_addr_str[0] = '\0';
        snprintf(s_peer_device_name, sizeof(s_peer_device_name), "Smartfon / Tablet");
        BleStartAdvertise();
    } else if (event->type == BLE_GAP_EVENT_REPEAT_PAIRING) {
        struct ble_gap_conn_desc desc;
        ble_gap_conn_find(event->repeat_pairing.conn_handle, &desc);
        ble_store_util_delete_peer(&desc.peer_id_addr);
        return BLE_GAP_REPEAT_PAIRING_RETRY;
    }
    return 0;
}

static void BleHostTask(void* param) { nimble_port_run(); nimble_port_freertos_deinit(); }
static void BleOnSync() { ble_hs_util_ensure_addr(0); BleStartAdvertise(); }

static void SendBleConsumerKey(uint16_t usage) {
    if (s_ble_conn_handle == BLE_HS_CONN_HANDLE_NONE) return;
    uint8_t buf[2] = { (uint8_t)(usage & 0xFF), (uint8_t)(usage >> 8) };
    ble_gatts_notify_custom(s_ble_conn_handle, s_hid_consumer_handle, ble_hs_mbuf_from_flat(buf, 2));
    vTaskDelay(pdMS_TO_TICKS(65));
    uint8_t zero[2] = {0, 0};
    ble_gatts_notify_custom(s_ble_conn_handle, s_hid_consumer_handle, ble_hs_mbuf_from_flat(zero, 2));
}

static void SendBleKbdKey(uint8_t modifier, uint8_t keycode) {
    if (s_ble_conn_handle == BLE_HS_CONN_HANDLE_NONE) return;
    uint8_t buf[8] = {modifier, 0, keycode, 0, 0, 0, 0, 0};
    ble_gatts_notify_custom(s_ble_conn_handle, s_hid_kbd_handle, ble_hs_mbuf_from_flat(buf, 8));
    vTaskDelay(pdMS_TO_TICKS(35));
    uint8_t zero[8] = {0};
    ble_gatts_notify_custom(s_ble_conn_handle, s_hid_kbd_handle, ble_hs_mbuf_from_flat(zero, 8));
    vTaskDelay(pdMS_TO_TICKS(25));
}

static void SendBleTypeText(const std::string& text) {
    for (char c : text) {
        uint8_t mod = 0, code = 0;
        if (c >= 'a' && c <= 'z') { code = 0x04 + (c - 'a'); }
        else if (c >= 'A' && c <= 'Z') { mod = 0x02; code = 0x04 + (c - 'A'); }
        else if (c >= '1' && c <= '9') { code = 0x1E + (c - '1'); }
        else if (c == '0') { code = 0x27; }
        else if (c == ' ') { code = 0x2C; }
        if (code != 0) SendBleKbdKey(mod, code);
    }
    SendBleKbdKey(0, 0x28);
}

static void SendBleMouseReport(uint8_t buttons, int8_t dx, int8_t dy, int8_t wheel) {
    if (s_ble_conn_handle == BLE_HS_CONN_HANDLE_NONE) return;
    uint8_t buf[4] = { buttons, (uint8_t)dx, (uint8_t)dy, (uint8_t)wheel };
    ble_gatts_notify_custom(s_ble_conn_handle, s_hid_mouse_handle, ble_hs_mbuf_from_flat(buf, 4));
}

static void SendBleMouseScroll(bool down_to_next) {
    SendBleMouseReport(0, 0, 120, 0);
    vTaskDelay(pdMS_TO_TICKS(15));
    SendBleMouseReport(0, 0, 120, 0);
    vTaskDelay(pdMS_TO_TICKS(15));
    SendBleMouseReport(0, 0, -55, 0);
    vTaskDelay(pdMS_TO_TICKS(25));
    int8_t wheel_step = down_to_next ? -6 : 6;
    for (int i = 0; i < 3; i++) { SendBleMouseReport(0, 0, 0, wheel_step); vTaskDelay(pdMS_TO_TICKS(20)); }
    int8_t dy = down_to_next ? -18 : 18;
    SendBleMouseReport(1, 0, 0, 0);
    vTaskDelay(pdMS_TO_TICKS(30));
    for (int i = 0; i < 6; i++) { SendBleMouseReport(1, 0, dy, 0); vTaskDelay(pdMS_TO_TICKS(18)); }
    SendBleMouseReport(0, 0, 0, 0);
}

static void SendBleMouseDoubleClick() {
    for (int tap = 0; tap < 2; tap++) {
        SendBleMouseReport(1, 0, 0, 0);
        vTaskDelay(pdMS_TO_TICKS(35));
        SendBleMouseReport(0, 0, 0, 0);
        vTaskDelay(pdMS_TO_TICKS(75));
    }
}
static const char* CharToMorse(char c) {
    switch (toupper((unsigned char)c)) {
        case 'A': return ".-";   case 'B': return "-..."; case 'C': return "-.-."; case 'D': return "-..";
        case 'E': return ".";    case 'F': return "..-."; case 'G': return "--.";  case 'H': return "....";
        case 'I': return "..";   case 'J': return ".---"; case 'K': return "-.-";  case 'L': return ".-..";
        case 'M': return "--";   case 'N': return "-.";   case 'O': return "---";  case 'P': return ".--.";
        case 'Q': return "--.-"; case 'R': return ".-.";  case 'S': return "...";  case 'T': return "-";
        case 'U': return "..-";  case 'V': return "...-"; case 'W': return ".--";  case 'X': return "-..-";
        case 'Y': return "-.--"; case 'Z': return "--..";
        case '0': return "-----"; case '1': return ".----"; case '2': return "..---"; case '3': return "...--";
        case '4': return "....-"; case '5': return "....."; case '6': return "-...."; case '7': return "--...";
        case '8': return "---.."; case '9': return "----.";
        default: return nullptr;
    }
}

static char MorseToChar(const std::string& code) {
    const char* table[36] = {
        ".-","-...","-.-.","-..",".","..-.","--.","....","..",".---","-.-",".-..",
        "--","-.","---",".--.","--.-",".-.","...","-","..-","...-",".--","-..-","-.--","--..",
        "-----",".----","..---","...--","....-",".....","-....","--...","---..","----."
    };
    const char* chars = "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
    for (int i = 0; i < 36; i++) { if (code == table[i]) return chars[i]; }
    return '?';
}

class Sticks3AudioCodec : public Es8311AudioCodec {
private:
    int last_hw_vol_ = 45;
public:
    Sticks3AudioCodec(void* i2c_master_handle, i2c_port_t i2c_port, int input_sample_rate, int output_sample_rate,
        gpio_num_t mclk, gpio_num_t bclk, gpio_num_t ws, gpio_num_t dout, gpio_num_t din,
        gpio_num_t pa_pin, uint8_t es8311_addr, bool use_mclk = true, bool pa_inverted = false)
        : Es8311AudioCodec(i2c_master_handle, i2c_port, input_sample_rate, output_sample_rate,
                          mclk, bclk, ws, dout, din, pa_pin, es8311_addr, use_mclk, pa_inverted) {}

    virtual void SetOutputVolume(int volume) override {
        if (s_silent_mode_global) {
            Es8311AudioCodec::SetOutputVolume(0);
            last_hw_vol_ = 0;
            output_volume_ = 0;
            return;
        }
        if (volume > 100) volume = 100;
        if (volume < 0) volume = 0;
        int target_hw = (int)(volume * 0.62f + 0.5f);
        while (last_hw_vol_ < target_hw) {
            last_hw_vol_ += 6;
            if (last_hw_vol_ > target_hw) last_hw_vol_ = target_hw;
            Es8311AudioCodec::SetOutputVolume(last_hw_vol_);
            vTaskDelay(pdMS_TO_TICKS(12));
        }
        if (last_hw_vol_ > target_hw) {
            last_hw_vol_ = target_hw;
            Es8311AudioCodec::SetOutputVolume(last_hw_vol_);
        }
        output_volume_ = volume;
        Settings settings("audio", true);
        settings.SetInt("output_volume", volume);
    }
};
class M5StackStickS3Board : public WifiBoard {
private:
    struct DailyAlarm {
        bool active = false;
        int hour = 0;
        int minute = 0;
        int last_triggered_yday = -1;
        char label[24] = "ALARM";
    };

    Button boot_button_;
    Button user_button_;
    LcdDisplay* display_;
    i2c_master_bus_handle_t i2c_bus_;
    M5PM1* pmic_;
    rmt_channel_handle_t ir_tx_chan_ = nullptr;
    rmt_encoder_handle_t ir_copy_encoder_ = nullptr;
    lv_obj_t* flashlight_overlay_ = nullptr;
    lv_obj_t* morse_panel_ = nullptr;
    lv_obj_t* study_card_ = nullptr;
    lv_obj_t* bt_badge_ = nullptr;
    lv_obj_t* bt_label_ = nullptr;
    lv_obj_t* timer_panel_ = nullptr;
    lv_obj_t* timer_bar_ = nullptr;
    lv_obj_t* timer_label_ = nullptr;
    lv_obj_t* silent_banner_ = nullptr;
    esp_timer_handle_t power_save_timer_ = nullptr;
    DailyAlarm alarms_[4];
    int64_t timer_end_us_ = 0;
    int64_t stopwatch_start_us_ = 0;
    int64_t stopwatch_accum_us_ = 0;
    int timer_total_sec_ = 0;
    int idle_seconds_ = 0;
    int keepalive_ticks_ = 0;
    int dim_level_ = 0;
    bool bt_initialized_ = false;
    bool bt_enabled_ = false;
    bool sos_mode_ = false;
    bool sos_phase_ = false;
    volatile bool stream_stop_flag_ = false;
    bool is_streaming_audio_ = false;
    int saved_vol_before_mute_ = 75;

    static void AudioStreamTask(void* arg) {
        auto* params = static_cast<std::pair<M5StackStickS3Board*, std::string>*>(arg);
        M5StackStickS3Board* self = params->first;
        std::string url = params->second;
        delete params;

        self->is_streaming_audio_ = true;
        self->stream_stop_flag_ = false;
        AudioCodec* codec = self->GetAudioCodec();
        if (codec) codec->EnableOutput(true);

        esp_http_client_config_t cfg = {};
        cfg.url = url.c_str();
        cfg.timeout_ms = 10000;
        cfg.crt_bundle_attach = esp_crt_bundle_attach;
        cfg.buffer_size = 4096;

        esp_http_client_handle_t client = esp_http_client_init(&cfg);
        if (client && esp_http_client_open(client, 0) == ESP_OK) {
            esp_http_client_fetch_headers(client);
            uint8_t header[44];
            esp_http_client_read(client, (char*)header, 44);
            std::vector<int16_t> pcm_buf(1024);
            while (!self->stream_stop_flag_) {
                int r = esp_http_client_read(client, (char*)pcm_buf.data(), pcm_buf.size() * sizeof(int16_t));
                if (r <= 0) break;
                size_t samples = r / sizeof(int16_t);
                if (samples > 0 && codec) {
                    std::vector<int16_t> chunk(pcm_buf.begin(), pcm_buf.begin() + samples);
                    codec->OutputData(chunk);
                }
            }
            esp_http_client_close(client);
        }
        if (client) esp_http_client_cleanup(client);
        self->is_streaming_audio_ = false;
        vTaskDelete(nullptr);
    }

    void StartAudioStream(const std::string& url, const std::string& title) {
        stream_stop_flag_ = true;
        vTaskDelay(pdMS_TO_TICKS(120));
        if (display_) display_->ShowNotification(("GRA: " + title).c_str(), 4000);
        auto* params = new std::pair<M5StackStickS3Board*, std::string>(this, url);
        xTaskCreatePinnedToCore(AudioStreamTask, "audio_stream", 6144, params, 4, nullptr, 1);
    }
    void SaveAlarmsToNvs() {
        nvs_handle_t nvs;
        if (nvs_open("alarms_cfg", NVS_READWRITE, &nvs) == ESP_OK) {
            nvs_set_blob(nvs, "list", alarms_, sizeof(alarms_));
            nvs_commit(nvs);
            nvs_close(nvs);
        }
    }

    void LoadAlarmsFromNvs() {
        nvs_handle_t nvs;
        if (nvs_open("alarms_cfg", NVS_READONLY, &nvs) == ESP_OK) {
            size_t sz = sizeof(alarms_);
            nvs_get_blob(nvs, "list", alarms_, &sz);
            nvs_close(nvs);
        }
    }

    void InitializeI2c() {
        i2c_master_bus_config_t i2c_bus_cfg = {};
        i2c_bus_cfg.i2c_port = I2C_NUM_0;
        i2c_bus_cfg.sda_io_num = AUDIO_CODEC_I2C_SDA_PIN;
        i2c_bus_cfg.scl_io_num = AUDIO_CODEC_I2C_SCL_PIN;
        i2c_bus_cfg.clk_source = I2C_CLK_SRC_DEFAULT;
        i2c_bus_cfg.glitch_ignore_cnt = 7;
        i2c_bus_cfg.flags.enable_internal_pullup = 1;
        ESP_ERROR_CHECK(i2c_new_master_bus(&i2c_bus_cfg, &i2c_bus_));
    }

        void InitializePm1() {
        pmic_ = new M5PM1();
        pmic_->begin(i2c_bus_, M5PM1_DEFAULT_ADDR);
        pmic_->setChargeEnable(true);
        pmic_->setBoostEnable(true);
        pmic_->pinMode(0, INPUT);
        pmic_->pinMode(2, OUTPUT);
        pmic_->gpioSetDrive(M5PM1_GPIO_NUM_2, M5PM1_GPIO_DRIVE_PUSHPULL);
        pmic_->digitalWrite(2, HIGH);
        vTaskDelay(pdMS_TO_TICKS(100));
        pmic_->pinMode(3, OUTPUT);
        pmic_->gpioSetDrive(M5PM1_GPIO_NUM_3, M5PM1_GPIO_DRIVE_PUSHPULL);
        pmic_->digitalWrite(3, HIGH);
        pmic_->setDoubleOffDisable(true);
        vTaskDelay(pdMS_TO_TICKS(20));
    }
    void SetBluetoothPower(bool enable) {
        if (enable) {
            esp_wifi_set_ps(WIFI_PS_MIN_MODEM);
            if (!bt_initialized_) {
                if (nimble_port_init() == ESP_OK) {
                    ble_hs_cfg.sync_cb = BleOnSync;
                    ble_hs_cfg.sm_io_cap = BLE_SM_IO_CAP_NO_IO;
                    ble_hs_cfg.sm_bonding = 1;
                    ble_hs_cfg.sm_mitm = 0;
                    ble_hs_cfg.sm_sc = 1;
                    ble_hs_cfg.sm_our_key_dist = BLE_SM_PAIR_KEY_DIST_ENC | BLE_SM_PAIR_KEY_DIST_ID;
                    ble_hs_cfg.sm_their_key_dist = BLE_SM_PAIR_KEY_DIST_ENC | BLE_SM_PAIR_KEY_DIST_ID;
                    ble_svc_gap_init();
                    ble_svc_gatt_init();
                    ble_svc_dis_init();
                    ble_gatts_count_cfg(s_hid_gatt_svcs);
                    ble_gatts_add_svcs(s_hid_gatt_svcs);
                    ble_svc_gap_device_name_set("Nieswiszczuk");
                    nimble_port_freertos_init(BleHostTask);
                    bt_initialized_ = true;
                }
            } else if (!bt_enabled_) {
                BleStartAdvertise();
            }
            bt_enabled_ = true;
        } else {
            bt_enabled_ = false;
            if (s_ble_conn_handle != BLE_HS_CONN_HANDLE_NONE) {
                ble_gap_terminate(s_ble_conn_handle, BLE_ERR_REM_USER_CONN_TERM);
                s_ble_conn_handle = BLE_HS_CONN_HANDLE_NONE;
            }
            ble_gap_adv_stop();
            Application::GetInstance().Schedule([this]() {
                if (display_) {
                    DisplayLockGuard lock(display_);
                    if (bt_badge_) { lv_obj_del(bt_badge_); bt_badge_ = nullptr; bt_label_ = nullptr; }
                }
            });
        }
    }

    void PlayShortClickBeep() {
        if (s_silent_mode_global) return;
        AudioCodec* codec = GetAudioCodec();
        if (!codec) return;
        const int sr = AUDIO_OUTPUT_SAMPLE_RATE;
        std::vector<int16_t> click(sr / 30);
        int period = sr / 1800;
        for (size_t i = 0; i < click.size(); i++) click[i] = ((i % period) < (period / 2)) ? 12000 : -12000;
        codec->OutputData(click);
    }

    void ToggleSilentMode() {
        s_silent_mode_global = !s_silent_mode_global;
        AudioCodec* codec = GetAudioCodec();
        DisplayLockGuard lock(display_);
        if (s_silent_mode_global) {
            if (codec) {
                int cur = codec->output_volume();
                if (cur > 10) saved_vol_before_mute_ = cur;
                codec->SetOutputVolume(0);
            }
            if (!silent_banner_ && display_) {
                silent_banner_ = lv_obj_create(lv_screen_active());
                lv_obj_set_size(silent_banner_, 131, 20);
                lv_obj_align(silent_banner_, LV_ALIGN_BOTTOM_MID, 0, -4);
                lv_obj_set_style_bg_color(silent_banner_, lv_color_hex(0xB00020), 0);
                lv_obj_set_style_border_width(silent_banner_, 0, 0);
                lv_obj_set_style_radius(silent_banner_, 6, 0);
                lv_obj_set_style_pad_all(silent_banner_, 0, 0);
                lv_obj_t* lbl = lv_label_create(silent_banner_);
                lv_label_set_text(lbl, "TRYB CICHY (TEKST)");
                lv_obj_set_style_text_color(lbl, lv_color_hex(0xFFFFFF), 0);
                lv_obj_center(lbl);
            }
        } else {
            if (silent_banner_) { lv_obj_del(silent_banner_); silent_banner_ = nullptr; }
            if (codec) { codec->SetOutputVolume(saved_vol_before_mute_ > 10 ? saved_vol_before_mute_ : 75); }
            PlayShortClickBeep();
            if (display_) display_->ShowNotification("TRYB GLOSOWY AKTYWNY", 2000);
        }
    }
    void UpdateTimerUiAndPowerSave() {
        keepalive_ticks_++;
        if (keepalive_ticks_ >= 5 && pmic_) {
            keepalive_ticks_ = 0;
            uint16_t vbat_ping = 0;
            pmic_->readVbat(&vbat_ping);
            pmic_->digitalWrite(2, HIGH);
            pmic_->digitalWrite(3, HIGH);
        }

        time_t now_ts = time(nullptr);
        struct tm tm_now;
        if (localtime_r(&now_ts, &tm_now) && tm_now.tm_year > 120) {
            for (int i = 0; i < 4; i++) {
                if (alarms_[i].active && alarms_[i].hour == tm_now.tm_hour &&
                    alarms_[i].minute == tm_now.tm_min && alarms_[i].last_triggered_yday != tm_now.tm_yday) {
                    alarms_[i].last_triggered_yday = tm_now.tm_yday;
                    std::string msg = std::string("BUDZIK: ") + alarms_[i].label;
                    Application::GetInstance().Schedule([this, msg]() {
                        GetBacklight()->SetBrightness(80);
                        if (display_) display_->ShowNotification(msg.c_str(), 8000);
                        if (!s_silent_mode_global) {
                            AudioCodec* codec = GetAudioCodec();
                            const int sr = AUDIO_OUTPUT_SAMPLE_RATE;
                            std::vector<int16_t> melody(sr / 4);
                            int freqs[6] = { 1760, 2217, 2637, 1760, 2217, 2637 };
                            for (int n = 0; n < 6; n++) {
                                int period = sr / freqs[n];
                                for (size_t k = 0; k < melody.size(); k++) melody[k] = ((k % period) < (period / 2)) ? 20000 : -20000;
                                if (codec) codec->OutputData(melody);
                                vTaskDelay(pdMS_TO_TICKS(80));
                            }
                        }
                    });
                }
            }
        }

        int64_t now = esp_timer_get_time();
        bool need_ui = (sos_mode_ && flashlight_overlay_ != nullptr) || bt_enabled_ || (timer_end_us_ > 0);
        if (need_ui && display_) {
            Application::GetInstance().Schedule([this, now]() {
                if (!display_) return;
                DisplayLockGuard lock(display_);
                if (sos_mode_ && flashlight_overlay_ != nullptr) {
                    sos_phase_ = !sos_phase_;
                    lv_obj_set_style_bg_color(flashlight_overlay_, sos_phase_ ? lv_color_hex(0xFFFFFF) : lv_color_hex(0xFF0000), 0);
                    GetBacklight()->SetBrightness(85);
                }
                if (bt_enabled_) {
                    if (!bt_badge_) {
                        bt_badge_ = lv_obj_create(lv_screen_active());
                        lv_obj_set_size(bt_badge_, 131, 18);
                        lv_obj_align(bt_badge_, LV_ALIGN_TOP_MID, 0, 24);
                        lv_obj_set_style_bg_color(bt_badge_, lv_color_hex(0x0284C7), 0);
                        lv_obj_set_style_bg_opa(bt_badge_, LV_OPA_90, 0);
                        lv_obj_set_style_border_width(bt_badge_, 0, 0);
                        lv_obj_set_style_radius(bt_badge_, 6, 0);
                        lv_obj_set_style_pad_all(bt_badge_, 0, 0);
                        bt_label_ = lv_label_create(bt_badge_);
                        lv_obj_set_style_text_color(bt_label_, lv_color_hex(0xFFFFFF), 0);
                        lv_obj_center(bt_label_);
                    }
                    if (bt_label_) {
                        char bt_txt[64];
                        if (s_ble_conn_handle != BLE_HS_CONN_HANDLE_NONE) snprintf(bt_txt, sizeof(bt_txt), "BT: %s", s_peer_device_name);
                        else snprintf(bt_txt, sizeof(bt_txt), "BT: Nieswiszczuk");
                        lv_label_set_text(bt_label_, bt_txt);
                    }
                }
                if (timer_end_us_ > 0) {
                    int64_t rem_us = timer_end_us_ - now;
                    int rem_sec = (rem_us > 0) ? (int)((rem_us + 999999LL) / 1000000LL) : 0;
                    char buf[24];
                    snprintf(buf, sizeof(buf), "%02d:%02d", rem_sec / 60, rem_sec % 60);
                    if (!timer_panel_) {
                        timer_panel_ = lv_obj_create(lv_screen_active());
                        lv_obj_set_size(timer_panel_, 131, 24);
                        lv_obj_align(timer_panel_, LV_ALIGN_TOP_MID, 0, bt_enabled_ ? 44 : 26);
                        lv_obj_set_style_bg_color(timer_panel_, lv_color_hex(0x161622), 0);
                        lv_obj_set_style_bg_opa(timer_panel_, LV_OPA_90, 0);
                        lv_obj_set_style_border_width(timer_panel_, 0, 0);
                        lv_obj_set_style_radius(timer_panel_, 6, 0);
                        lv_obj_set_style_pad_all(timer_panel_, 2, 0);
                        timer_bar_ = lv_bar_create(timer_panel_);
                        lv_obj_set_size(timer_bar_, 78, 10);
                        lv_obj_align(timer_bar_, LV_ALIGN_LEFT_MID, 4, 0);
                        lv_bar_set_range(timer_bar_, 0, timer_total_sec_ > 0 ? timer_total_sec_ : 1);
                        lv_obj_set_style_bg_color(timer_bar_, lv_color_hex(0x333344), LV_PART_MAIN);
                        lv_obj_set_style_bg_color(timer_bar_, lv_color_hex(0xFFB347), LV_PART_INDICATOR);
                        timer_label_ = lv_label_create(timer_panel_);
                        lv_obj_align(timer_label_, LV_ALIGN_RIGHT_MID, -4, 0);
                        lv_obj_set_style_text_color(timer_label_, lv_color_hex(0xFFFFFF), 0);
                    }
                    if (timer_bar_) lv_bar_set_value(timer_bar_, rem_sec, LV_ANIM_OFF);
                    if (timer_label_) lv_label_set_text(timer_label_, buf);
                }
            });
        }

        if (timer_end_us_ > 0 && (timer_end_us_ - now) <= 0) {
            timer_end_us_ = 0;
            Application::GetInstance().Schedule([this]() {
                vTaskDelay(pdMS_TO_TICKS(500));
                if (display_) {
                    DisplayLockGuard lock(display_);
                    if (timer_panel_) { lv_obj_del(timer_panel_); timer_panel_ = nullptr; timer_bar_ = nullptr; timer_label_ = nullptr; }
                    display_->ShowNotification("00:00 KONIEC CZASU!", 5000);
                }
                GetBacklight()->SetBrightness(65);
                if (!s_silent_mode_global) {
                    AudioCodec* codec = GetAudioCodec();
                    const int sr = AUDIO_OUTPUT_SAMPLE_RATE;
                    std::vector<int16_t> beep(sr / 5);
                    for (int b = 0; b < 4; b++) {
                        int period = sr / 2200;
                        for (size_t i = 0; i < beep.size(); i++) beep[i] = ((i % period) < (period / 2)) ? 18000 : -18000;
                        if (codec) codec->OutputData(beep);
                        vTaskDelay(pdMS_TO_TICKS(150));
                    }
                }
            });
        }

        if (flashlight_overlay_ != nullptr || morse_panel_ != nullptr || study_card_ != nullptr || is_streaming_audio_) return;
        auto state = Application::GetInstance().GetDeviceState();
        if (state == kDeviceStateIdle && timer_end_us_ == 0) {
            idle_seconds_++;
            if (idle_seconds_ == 8 && dim_level_ < 1) {
                dim_level_ = 1;
                GetBacklight()->SetBrightness(6);
                esp_wifi_set_ps(WIFI_PS_MIN_MODEM);
            } else if (idle_seconds_ >= 18 && dim_level_ < 2) {
                dim_level_ = 2;
                GetBacklight()->SetBrightness(0);
                esp_wifi_set_ps(WIFI_PS_MIN_MODEM);
            }
        } else {
            idle_seconds_ = 0;
            if (dim_level_ > 0) {
                dim_level_ = 0;
                GetBacklight()->SetBrightness(45);
                esp_wifi_set_ps(WIFI_PS_MIN_MODEM);
            }
        }
    }

    void InitializeSystemTimer() {
        esp_timer_create_args_t timer_args = {};
        timer_args.callback = [](void* arg) { static_cast<M5StackStickS3Board*>(arg)->UpdateTimerUiAndPowerSave(); };
        timer_args.arg = this;
        timer_args.dispatch_method = ESP_TIMER_TASK;
        timer_args.name = "sys_tick";
        if (esp_timer_create(&timer_args, &power_save_timer_) == ESP_OK) {
            esp_timer_start_periodic(power_save_timer_, 1000000);
        }
    }
    void InitializeIr() {
        rmt_tx_channel_config_t tx_cfg = {};
        tx_cfg.gpio_num = GPIO_NUM_46;
        tx_cfg.clk_src = RMT_CLK_SRC_DEFAULT;
        tx_cfg.resolution_hz = 1000000;
        tx_cfg.mem_block_symbols = 64;
        tx_cfg.trans_queue_depth = 4;
        if (rmt_new_tx_channel(&tx_cfg, &ir_tx_chan_) == ESP_OK) {
            rmt_carrier_config_t carrier = {};
            carrier.frequency_hz = 38000;
            carrier.duty_cycle = 0.33;
            rmt_apply_carrier(ir_tx_chan_, &carrier);
            rmt_copy_encoder_config_t enc_cfg = {};
            rmt_new_copy_encoder(&enc_cfg, &ir_copy_encoder_);
            rmt_enable(ir_tx_chan_);
        }
    }

    void SendSamsungIr(uint16_t addr, uint16_t cmd) {
        if (!ir_tx_chan_ || !ir_copy_encoder_) return;
        uint32_t data = ((uint32_t)addr) | ((uint32_t)cmd << 16);
        std::vector<rmt_symbol_word_t> syms;
        syms.reserve(34);
        rmt_symbol_word_t hdr = {};
        hdr.level0 = 1; hdr.duration0 = 4500;
        hdr.level1 = 0; hdr.duration1 = 4500;
        syms.push_back(hdr);
        for (int i = 0; i < 32; i++) {
            rmt_symbol_word_t bit = {};
            bit.level0 = 1; bit.duration0 = 560;
            bit.level1 = 0; bit.duration1 = ((data >> i) & 1) ? 1690 : 560;
            syms.push_back(bit);
        }
        rmt_symbol_word_t stop = {};
        stop.level0 = 1; stop.duration0 = 560;
        stop.level1 = 0; stop.duration1 = 5000;
        syms.push_back(stop);
        rmt_transmit_config_t tx_conf = {};
        rmt_transmit(ir_tx_chan_, ir_copy_encoder_, syms.data(), syms.size() * sizeof(rmt_symbol_word_t), &tx_conf);
        rmt_tx_wait_all_done(ir_tx_chan_, 200);
    }

    bool SendSavedIr(const std::string& name) {
        if (!ir_tx_chan_ || !ir_copy_encoder_) return false;
        nvs_handle_t nvs;
        if (nvs_open("ir_codes", NVS_READONLY, &nvs) != ESP_OK) return false;
        size_t sz = 0;
        if (nvs_get_blob(nvs, name.c_str(), nullptr, &sz) != ESP_OK || sz == 0) {
            nvs_close(nvs);
            return false;
        }
        std::vector<rmt_symbol_word_t> syms(sz / sizeof(rmt_symbol_word_t));
        nvs_get_blob(nvs, name.c_str(), syms.data(), &sz);
        nvs_close(nvs);
        rmt_transmit_config_t tx_conf = {};
        rmt_transmit(ir_tx_chan_, ir_copy_encoder_, syms.data(), sz, &tx_conf);
        rmt_tx_wait_all_done(ir_tx_chan_, 200);
        return true;
    }
    void InitializeSpi() {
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
        esp_lcd_panel_invert_color(panel, DISPLAY_INVERT_COLOR);
        esp_lcd_panel_swap_xy(panel, DISPLAY_SWAP_XY);
        esp_lcd_panel_mirror(panel, DISPLAY_MIRROR_X, DISPLAY_MIRROR_Y);
        display_ = new SpiLcdDisplay(panel_io, panel, DISPLAY_WIDTH, DISPLAY_HEIGHT, DISPLAY_OFFSET_X, DISPLAY_OFFSET_Y,
            DISPLAY_MIRROR_X, DISPLAY_MIRROR_Y, DISPLAY_SWAP_XY);
    }

    void InitializeTools() {
        auto& mcp = McpServer::GetInstance();

        mcp.AddTool("self.device.bateria", "Sprawdz stan baterii, napiecie, ladowanie i szacowany czas pracy.",
            PropertyList(), [this](const PropertyList& props) -> ReturnValue {
                uint16_t mv = 0;
                if (pmic_) pmic_->readVbat(&mv);
                bool chg = (mv > 4180);
                int pct = ((int)mv - 3300) * 100 / 880;
                if (pct > 100) pct = 100;
                if (pct < 0) pct = 0;
                int mins_left = (pct * 480) / 100;
                char buf[160];
                snprintf(buf, sizeof(buf), "Bateria: %d procent (%u miliwoltow), ladowanie: %s, szacowany czas pracy: okolo %d godzin i %d minut.",
                    pct, mv, chg ? "tak" : "nie", mins_left / 60, mins_left % 60);
                return std::string(buf);
            });

        mcp.AddTool("self.device.budzik", "Ustaw lub usun budzik na konkretna godzine (godzina 0-23, minuta 0-59, etykieta).",
            PropertyList({
                Property("godzina", kPropertyTypeInteger),
                Property("minuta", kPropertyTypeInteger),
                Property("etykieta", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                int h = props["godzina"].value<int>();
                int m = props["minuta"].value<int>();
                std::string lbl = props["etykieta"].value<std::string>();
                if (h < 0) {
                    for (int i = 0; i < 4; i++) alarms_[i].active = false;
                    SaveAlarmsToNvs();
                    return "Wszystkie budziki usuniete.";
                }
                int slot = 0;
                for (int i = 0; i < 4; i++) { if (!alarms_[i].active) { slot = i; break; } }
                alarms_[slot].active = true;
                alarms_[slot].hour = h % 24;
                alarms_[slot].minute = m % 60;
                alarms_[slot].last_triggered_yday = -1;
                snprintf(alarms_[slot].label, sizeof(alarms_[slot].label), "%s", lbl.empty() ? "BUDZIK" : lbl.c_str());
                SaveAlarmsToNvs();
                char buf[96];
                snprintf(buf, sizeof(buf), "Ustawiono budzik na %02d:%02d (%s).", alarms_[slot].hour, alarms_[slot].minute, alarms_[slot].label);
                if (display_) display_->ShowNotification(buf, 3000);
                return std::string(buf);
            });

        mcp.AddTool("self.device.minutnik", "Ustaw lub anuluj minutnik odliczajacy czas w sekundach.",
            PropertyList({ Property("sekundy", kPropertyTypeInteger) }),
            [this](const PropertyList& props) -> ReturnValue {
                int sec = props["sekundy"].value<int>();
                if (sec <= 0) {
                    timer_end_us_ = 0;
                    timer_total_sec_ = 0;
                    Application::GetInstance().Schedule([this]() {
                        if (display_) {
                            DisplayLockGuard lock(display_);
                            if (timer_panel_) { lv_obj_del(timer_panel_); timer_panel_ = nullptr; timer_bar_ = nullptr; timer_label_ = nullptr; }
                            display_->ShowNotification("Minutnik anulowany", 2000);
                        }
                    });
                    return "Minutnik anulowany.";
                }
                timer_total_sec_ = sec;
                timer_end_us_ = esp_timer_get_time() + (int64_t)sec * 1000000LL;
                char buf[64];
                snprintf(buf, sizeof(buf), "Ustawiono minutnik na %d sekund.", sec);
                return std::string(buf);
            });

        mcp.AddTool("self.device.pomodoro", "Uruchom sesje nauki Pomodoro (25 minut nauki lub 5 minut przerwy).",
            PropertyList({ Property("tryb", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string tryb = props["tryb"].value<std::string>();
                int sec = (tryb == "przerwa") ? 300 : 1500;
                timer_total_sec_ = sec;
                timer_end_us_ = esp_timer_get_time() + (int64_t)sec * 1000000LL;
                if (display_) display_->ShowNotification(tryb == "przerwa" ? "PRZERWA 5 MIN" : "POMODORO 25 MIN", 3000);
                return (tryb == "przerwa") ? "Start 5 minut przerwy!" : "Start 25 minut skupienia Pomodoro!";
            });

        mcp.AddTool("self.device.stoper", "Steruj stoperem (akcja: start, stop, reset).",
            PropertyList({ Property("akcja", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string act = props["akcja"].value<std::string>();
                int64_t now = esp_timer_get_time();
                if (act == "start") {
                    if (stopwatch_start_us_ == 0) stopwatch_start_us_ = now;
                    if (display_) display_->ShowNotification("STOPER: START", 2000);
                    return "Stoper uruchomiony.";
                } else if (act == "stop") {
                    if (stopwatch_start_us_ > 0) {
                        stopwatch_accum_us_ += (now - stopwatch_start_us_);
                        stopwatch_start_us_ = 0;
                    }
                    int sec = (int)(stopwatch_accum_us_ / 1000000LL);
                    char buf[64];
                    snprintf(buf, sizeof(buf), "Stoper zatrzymany: %d minut i %d sekund.", sec / 60, sec % 60);
                    if (display_) display_->ShowNotification(buf, 3500);
                    return std::string(buf);
                } else {
                    stopwatch_start_us_ = 0;
                    stopwatch_accum_us_ = 0;
                    if (display_) display_->ShowNotification("STOPER: 00:00", 2000);
                    return "Stoper wyzerowany.";
                }
            });
        mcp.AddTool("self.device.oddech", "Uruchom cwiczenie oddechowe 4-4-4 na uspokojenie przed sprawdzianem lub wystepem.",
            PropertyList(), [this](const PropertyList& props) -> ReturnValue {
                Application::GetInstance().Schedule([this]() {
                    for (int cycle = 0; cycle < 2; cycle++) {
                        if (display_) display_->ShowNotification("WDECH (4 sekundy)...", 3800);
                        GetBacklight()->SetBrightness(85);
                        vTaskDelay(pdMS_TO_TICKS(4000));
                        if (display_) display_->ShowNotification("ZATRZYMAJ POWIETRZE (4s)...", 3800);
                        vTaskDelay(pdMS_TO_TICKS(4000));
                        if (display_) display_->ShowNotification("SPOKOJNY WYDECH (4s)...", 3800);
                        GetBacklight()->SetBrightness(20);
                        vTaskDelay(pdMS_TO_TICKS(4000));
                    }
                    GetBacklight()->SetBrightness(45);
                    if (display_) display_->ShowNotification("BRAWO! PELEN SPOKOJ", 2500);
                });
                return "Rozpoczynam cwiczenie oddechowe na ekranie.";
            });

        mcp.AddTool("self.device.mors", "Koduj lub odkoduj wiadomosc alfabetem Morse'a na ekranie.",
            PropertyList({
                Property("tryb", kPropertyTypeString),
                Property("tekst", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string tryb = props["tryb"].value<std::string>();
                std::string txt = props["tekst"].value<std::string>();
                std::string result_str;
                if (tryb == "odkoduj") {
                    std::string cur;
                    for (size_t i = 0; i <= txt.size(); i++) {
                        char c = (i < txt.size()) ? txt[i] : ' ';
                        if (c == '.' || c == '-') cur += c;
                        else if (c == '/') { if (!cur.empty()) { result_str += MorseToChar(cur); cur.clear(); } result_str += ' '; }
                        else { if (!cur.empty()) { result_str += MorseToChar(cur); cur.clear(); } }
                    }
                } else {
                    for (char c : txt) {
                        if (c == ' ') { result_str += "/ "; continue; }
                        const char* m = CharToMorse(c);
                        if (m) { result_str += m; result_str += ' '; }
                    }
                }
                Application::GetInstance().Schedule([this, result_str]() {
                    if (!display_) return;
                    DisplayLockGuard lock(display_);
                    if (morse_panel_) { lv_obj_del(morse_panel_); morse_panel_ = nullptr; }
                    morse_panel_ = lv_obj_create(lv_screen_active());
                    lv_obj_set_size(morse_panel_, 131, 130);
                    lv_obj_align(morse_panel_, LV_ALIGN_CENTER, 0, 10);
                    lv_obj_set_style_bg_color(morse_panel_, lv_color_hex(0x0B132B), 0);
                    lv_obj_set_style_border_color(morse_panel_, lv_color_hex(0x38BDF8), 0);
                    lv_obj_set_style_border_width(morse_panel_, 2, 0);
                    lv_obj_set_style_radius(morse_panel_, 10, 0);
                    lv_obj_t* lbl = lv_label_create(morse_panel_);
                    lv_label_set_long_mode(lbl, LV_LABEL_LONG_WRAP);
                    lv_obj_set_width(lbl, 118);
                    lv_label_set_text(lbl, result_str.c_str());
                    lv_obj_set_style_text_color(lbl, lv_color_hex(0xFFFFFF), 0);
                    lv_obj_center(lbl);
                });
                return (tryb == "odkoduj") ? ("Odkodowano tekst: " + result_str) : ("Zakodowano Morse'em na ekranie: " + result_str);
            });

        mcp.AddTool("self.device.karta_nauki", "Wyswietl wzor, definicje lub fiszke na ekranie (wyslij pusty tekst aby zamknac).",
            PropertyList({
                Property("tytul", kPropertyTypeString),
                Property("tresc", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string title = props["tytul"].value<std::string>();
                std::string body = props["tresc"].value<std::string>();
                Application::GetInstance().Schedule([this, title, body]() {
                    if (!display_) return;
                    DisplayLockGuard lock(display_);
                    if (study_card_) { lv_obj_del(study_card_); study_card_ = nullptr; }
                    if (body.empty()) return;
                    study_card_ = lv_obj_create(lv_screen_active());
                    lv_obj_set_size(study_card_, 131, 150);
                    lv_obj_align(study_card_, LV_ALIGN_CENTER, 0, 8);
                    lv_obj_set_style_bg_color(study_card_, lv_color_hex(0x102A43), 0);
                    lv_obj_set_style_border_color(study_card_, lv_color_hex(0x38BDF8), 0);
                    lv_obj_set_style_border_width(study_card_, 2, 0);
                    lv_obj_set_style_radius(study_card_, 10, 0);
                    lv_obj_t* lbl = lv_label_create(study_card_);
                    lv_label_set_long_mode(lbl, LV_LABEL_LONG_WRAP);
                    lv_obj_set_width(lbl, 118);
                    std::string full = title + "\n\n" + body;
                    lv_label_set_text(lbl, full.c_str());
                    lv_obj_set_style_text_color(lbl, lv_color_hex(0xFFFFFF), 0);
                    lv_obj_center(lbl);
                });
                return body.empty() ? "Zamknieto karte nauki." : "Wyswietlono karte nauki na ekranie.";
            });

        mcp.AddTool("self.device.latarka", "Steruj latarka ekranowa (tryb: wlacz, wylacz, sos).",
            PropertyList({ Property("tryb", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string mode = props["tryb"].value<std::string>();
                Application::GetInstance().Schedule([this, mode]() {
                    if (!display_) return;
                    DisplayLockGuard lock(display_);
                    if (mode == "wylacz") {
                        sos_mode_ = false;
                        if (flashlight_overlay_) { lv_obj_del(flashlight_overlay_); flashlight_overlay_ = nullptr; }
                        GetBacklight()->SetBrightness(45);
                    } else {
                        sos_mode_ = (mode == "sos");
                        if (!flashlight_overlay_) {
                            flashlight_overlay_ = lv_obj_create(lv_screen_active());
                            lv_obj_set_size(flashlight_overlay_, DISPLAY_WIDTH, DISPLAY_HEIGHT);
                            lv_obj_set_pos(flashlight_overlay_, 0, 0);
                            lv_obj_set_style_border_width(flashlight_overlay_, 0, 0);
                            lv_obj_set_style_radius(flashlight_overlay_, 0, 0);
                        }
                        lv_obj_set_style_bg_color(flashlight_overlay_, lv_color_hex(0xFFFFFF), 0);
                        GetBacklight()->SetBrightness(85);
                    }
                });
                return "Latarka: " + mode;
            });

        mcp.AddTool("self.device.tryb_cichy", "Wlacz lub wylacz tryb cichy (glosnik 0 procent, odpowiedzi tylko tekstem na ekranie).",
            PropertyList({ Property("wlacz", kPropertyTypeBoolean) }),
            [this](const PropertyList& props) -> ReturnValue {
                bool want = props["wlacz"].value<bool>();
                if (want != s_silent_mode_global) ToggleSilentMode();
                return want ? "Tryb cichy wlaczony." : "Tryb glosowy przywrocony.";
            });

        mcp.AddTool("self.ir.wyslij", "Wyslij sygnal podczerwieni IR do TV Samsung lub zapisanego pilota (przycisk: tv_power, tv_vol_up, tv_vol_down, tv_ch_up, tv_ch_down, tv_mute).",
            PropertyList({ Property("przycisk", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string name = props["przycisk"].value<std::string>();
                if (SendSavedIr(name)) return "Wyslano zapisany sygnal IR: " + name;
                if (name == "tv_power")   { SendSamsungIr(0x0707, 0xFD02); return "Wyslano zasilanie TV."; }
                if (name == "tv_vol_up")  { SendSamsungIr(0x0707, 0xF807); return "Podglosniono TV."; }
                if (name == "tv_vol_down"){ SendSamsungIr(0x0707, 0xF40B); return "Sciszono TV."; }
                if (name == "tv_ch_up")   { SendSamsungIr(0x0707, 0xED12); return "Przelaczono kanal w gore."; }
                if (name == "tv_ch_down") { SendSamsungIr(0x0707, 0xEF10); return "Przelaczono kanal w dol."; }
                if (name == "tv_mute")    { SendSamsungIr(0x0707, 0xF00F); return "Wyciszono TV."; }
                return "Przycisk " + name + " nie jest jeszcze nauczony.";
            });

        mcp.AddTool("self.audio.odtworz",
            "Odtwarza strumien audio (plik WAV 24kHz lub strumien proxy) bezposrednio na glosniku M5StickS3.",
            PropertyList({
                Property("url", kPropertyTypeString),
                Property("tytul", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string url = props["url"].value<std::string>();
                std::string title = props["tytul"].value<std::string>();
                StartAudioStream(url, title);
                return "Odtwarzam na glosniku: " + title + ". Kliknij przycisk BOOT lub powiedz Stop, aby zatrzymac.";
            });

        mcp.AddTool("self.audio.stop", "Zatrzymuje aktualnie odtwarzany strumien audio lub metronom.",
            PropertyList(),
            [this](const PropertyList& props) -> ReturnValue {
                stream_stop_flag_ = true;
                if (display_) display_->ShowNotification("Zatrzymano audio", 2000);
                return "Zatrzymalem odtwarzanie.";
            });

        mcp.AddTool("self.audio.metronom",
            "Muzyczny i taneczny metronom z akcentem na 1 (podaj tempo bpm od 50 do 200 oraz liczbe uderzen np. 32).",
            PropertyList({
                Property("bpm", kPropertyTypeInteger),
                Property("uderzenia", kPropertyTypeInteger)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                int bpm = props["bpm"].value<int>();
                int beats = props["uderzenia"].value<int>();
                if (bpm < 50) bpm = 50;
                if (bpm > 200) bpm = 200;
                if (beats <= 0) beats = 32;
                if (beats > 128) beats = 128;
                stream_stop_flag_ = false;
                Application::GetInstance().Schedule([this, bpm, beats]() {
                    AudioCodec* codec = GetAudioCodec();
                    if (!codec || s_silent_mode_global) return;
                    const int sr = AUDIO_OUTPUT_SAMPLE_RATE;
                    int beat_ms = 60000 / bpm;
                    std::vector<int16_t> tick_hi(sr / 25), tick_lo(sr / 25);
                    for (size_t i = 0; i < tick_hi.size(); i++) tick_hi[i] = ((i % (sr / 1600)) < (sr / 3200)) ? 18000 : -18000;
                    for (size_t i = 0; i < tick_lo.size(); i++) tick_lo[i] = ((i % (sr / 1000)) < (sr / 2000)) ? 13000 : -13000;
                    for (int b = 0; b < beats && !stream_stop_flag_; b++) {
                        codec->OutputData((b % 4 == 0) ? tick_hi : tick_lo);
                        if (beat_ms > 45) vTaskDelay(pdMS_TO_TICKS(beat_ms - 40));
                    }
                });
                return "Uruchomilem metronom " + std::to_string(bpm) + " BPM na " + std::to_string(beats) + " uderzen.";
            });

        mcp.AddTool("self.audio.melodia", "Odtwarza na glosniku urzadzenia wbudowana melodie (typ: sukces, relaks, pobudka).",
            PropertyList({ Property("typ", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string typ = props["typ"].value<std::string>();
                Application::GetInstance().Schedule([this, typ]() {
                    AudioCodec* codec = GetAudioCodec();
                    if (!codec || s_silent_mode_global) return;
                    const int sr = AUDIO_OUTPUT_SAMPLE_RATE;
                    std::vector<int16_t> note(sr / 5);
                    int freqs[5] = { 523, 659, 784, 1046, 784 };
                    if (typ == "relaks") { int f2[5] = { 392, 440, 523, 587, 523 }; memcpy(freqs, f2, sizeof(freqs)); }
                    for (int n = 0; n < 5; n++) {
                        int period = sr / freqs[n];
                        for (size_t i = 0; i < note.size(); i++) note[i] = ((i % period) < (period / 2)) ? 14000 : -14000;
                        codec->OutputData(note);
                        vTaskDelay(pdMS_TO_TICKS(40));
                    }
                });
                return "Odtworzylem melodie " + typ + " na glosniku!";
            });

        mcp.AddTool("self.bluetooth.zasilanie", "Wlacz lub wylacz Bluetooth (akcja: wlacz, wylacz, status).",
            PropertyList({ Property("akcja", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string act = props["akcja"].value<std::string>();
                if (act == "wlacz") {
                    SetBluetoothPower(true);
                    return "Bluetooth wlaczony. W telefonie polacz sie z urzadzeniem Nieswiszczuk.";
                } else if (act == "wylacz") {
                    SetBluetoothPower(false);
                    return "Bluetooth wylaczony.";
                }
                if (!bt_enabled_) return "Bluetooth wylaczony.";
                if (s_ble_conn_handle != BLE_HS_CONN_HANDLE_NONE) {
                    return std::string("Bluetooth polaczony z: ") + s_peer_device_name + " (" + s_peer_addr_str + ").";
                }
                return "Bluetooth aktywny, czeka na polaczenie jako Nieswiszczuk.";
            });

        mcp.AddTool("self.bluetooth.pilot",
            "Steruj smartfonem/komputerem przez Bluetooth (akcja: play_pause, nastepny, poprzedni, glosniej, scisz, wycisz, aparat, strona_glowna, wstecz, enter, w gore, w dol, spacja, polub).",
            PropertyList({
                Property("akcja", kPropertyTypeString),
                Property("tekst", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string act = props["akcja"].value<std::string>();
                std::string txt = props["tekst"].value<std::string>();
                if (!bt_enabled_) return "Najpierw wlacz Bluetooth komenda Wlacz Bluetooth.";
                if (s_ble_conn_handle == BLE_HS_CONN_HANDLE_NONE) return "Polacz w ustawieniach telefonu urzadzenie Nieswiszczuk.";
                if (!txt.empty()) {
                    SendBleTypeText(txt);
                    return "Wpisano na telefonie: " + txt;
                }
                if (act == "play_pause")    { SendBleConsumerKey(0x00CD); return "Play/Pauza."; }
                if (act == "nastepny")      { SendBleConsumerKey(0x00B5); return "Nastepny utwor."; }
                if (act == "poprzedni")     { SendBleConsumerKey(0x00B6); return "Poprzedni utwor."; }
                if (act == "glosniej")      { SendBleConsumerKey(0x00E9); return "Glosniej."; }
                if (act == "scisz")         { SendBleConsumerKey(0x00EA); return "Sciszono."; }
                if (act == "wycisz")        { SendBleConsumerKey(0x00E2); return "Wyciszono."; }
                if (act == "aparat")        { SendBleConsumerKey(0x00EA); return "Zrobiono zdjecie aparatem."; }
                if (act == "strona_glowna") { SendBleConsumerKey(0x0223); return "Ekran glowny."; }
                if (act == "wstecz")        { SendBleConsumerKey(0x0224); return "Wstecz."; }
                if (act == "enter")         { SendBleKbdKey(0, 0x28); return "Enter."; }
                if (act == "spacja")        { SendBleKbdKey(0, 0x2C); return "Spacja."; }
                if (act == "w dol")         { SendBleMouseScroll(true); return "Przesunieto w dol."; }
                if (act == "w gore")        { SendBleMouseScroll(false); return "Przesunieto w gore."; }
                if (act == "polub")         { SendBleMouseDoubleClick(); return "Polubiono podwojnym kliknieciem."; }
                return "Nieznana akcja pilota.";
            });
    }

    void InitializeButtons() {
        boot_button_.OnClick([this]() {
            idle_seconds_ = 0; dim_level_ = 0; sos_mode_ = false;
            stream_stop_flag_ = true;
            if (flashlight_overlay_ != nullptr || morse_panel_ != nullptr || study_card_ != nullptr) {
                Application::GetInstance().Schedule([this]() {
                    if (!display_) return;
                    DisplayLockGuard lock(display_);
                    if (flashlight_overlay_) { lv_obj_del(flashlight_overlay_); flashlight_overlay_ = nullptr; }
                    if (morse_panel_) { lv_obj_del(morse_panel_); morse_panel_ = nullptr; }
                    if (study_card_) { lv_obj_del(study_card_); study_card_ = nullptr; }
                    GetBacklight()->SetBrightness(45);
                });
                return;
            }
            GetBacklight()->SetBrightness(45);
            auto& app = Application::GetInstance();
            if (app.GetDeviceState() == kDeviceStateStarting) {
                EnterWifiConfigMode();
                return;
            }
            app.ToggleChatState();
        });

        boot_button_.OnDoubleClick([this]() {
            idle_seconds_ = 0; dim_level_ = 0;
            ToggleSilentMode();
        });

        user_button_.OnClick([this]() {
            idle_seconds_ = 0; dim_level_ = 0;
            if (s_silent_mode_global) return;
            auto codec = GetAudioCodec();
            int vol = codec->output_volume() + 15;
            if (vol > 100) vol = 25;
            codec->SetOutputVolume(vol);
            PlayShortClickBeep();
            char buf[32];
            snprintf(buf, sizeof(buf), "GLOSNOSC: %d%%", vol);
            GetDisplay()->ShowNotification(buf, 1500);
        });

        user_button_.OnDoubleClick([this]() {
            idle_seconds_ = 0; dim_level_ = 0;
            bool next_state = !bt_enabled_;
            SetBluetoothPower(next_state);
            PlayShortClickBeep();
            GetDisplay()->ShowNotification(next_state ? "BT: WLACZONY" : "BT: WYLACZONY", 2000);
        });
    }


public:
    M5StackStickS3Board() :
        boot_button_(BOOT_BUTTON_GPIO),
        user_button_(USER_BUTTON_GPIO) {
        setenv("TZ", "CET-1CEST,M3.5.0,M10.5.0/3", 1);
        tzset();
        LoadAlarmsFromNvs();
        InitializeI2c();
        InitializePm1();
        InitializeSpi();
        InitializeLcdDisplay();
        InitializeIr();
        InitializeTools();
        InitializeButtons();
        InitializeSystemTimer();
        GetBacklight()->SetBrightness(45);
    }
    virtual bool GetBatteryLevel(int& level, bool& charging, bool& discharging) override {
        uint16_t mv = 0;
        if (pmic_) pmic_->readVbat(&mv);
        int pct = ((int)mv - 3300) * 100 / 880;
        if (pct > 100) pct = 100;
        if (pct < 0) pct = 0;
        level = pct;
        charging = (mv > 4180);
        discharging = !charging;
        return true;
    }


    virtual Display* GetDisplay() override { return display_; }

    virtual AudioCodec* GetAudioCodec() override {
        static Sticks3AudioCodec audio_codec(
            i2c_bus_, I2C_NUM_0, AUDIO_INPUT_SAMPLE_RATE, AUDIO_OUTPUT_SAMPLE_RATE,
            AUDIO_I2S_GPIO_MCLK, AUDIO_I2S_GPIO_BCLK, AUDIO_I2S_GPIO_WS, AUDIO_I2S_GPIO_DOUT, AUDIO_I2S_GPIO_DIN,
            AUDIO_CODEC_GPIO_PA, AUDIO_CODEC_ES8311_ADDR, true, false);
        return &audio_codec;
    }

    virtual Backlight* GetBacklight() override {
        static PwmBacklight backlight(DISPLAY_BACKLIGHT_PIN, DISPLAY_BACKLIGHT_OUTPUT_INVERT);
        return &backlight;
    }
};


DECLARE_BOARD(M5StackStickS3Board);
