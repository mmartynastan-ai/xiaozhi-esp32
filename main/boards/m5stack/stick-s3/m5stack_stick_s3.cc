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
#include <esp_timer.h>
#include <esp_wifi.h>
#include <esp_random.h>
#include <nvs.h>
#include <wifi_manager.h>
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
#include <freertos/queue.h>
#include <vector>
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
    { .uuid = &UUID_REPORT_REF.u, .att_flags = BLE_ATT_F_READ, .access_cb = HidChrAccessCb, .arg = (void*)4 },
    { 0 }
};

static const struct ble_gatt_dsc_def s_dsc_kbd[] = {
    { .uuid = &UUID_REPORT_REF.u, .att_flags = BLE_ATT_F_READ, .access_cb = HidChrAccessCb, .arg = (void*)5 },
    { 0 }
};

static const struct ble_gatt_dsc_def s_dsc_mouse[] = {
    { .uuid = &UUID_REPORT_REF.u, .att_flags = BLE_ATT_F_READ, .access_cb = HidChrAccessCb, .arg = (void*)6 },
    { 0 }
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
    { .type = BLE_GATT_SVC_TYPE_PRIMARY, .uuid = &UUID_HID_SVC.u, .characteristics = s_hid_chrs },
    { 0 }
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
    for (int i = 0; i < 3; i++) {
        SendBleMouseReport(0, 0, 0, wheel_step);
        vTaskDelay(pdMS_TO_TICKS(20));
    }

    int8_t dy = down_to_next ? -18 : 18;
    SendBleMouseReport(1, 0, 0, 0);
    vTaskDelay(pdMS_TO_TICKS(30));
    for (int i = 0; i < 6; i++) {
        SendBleMouseReport(1, 0, dy, 0);
        vTaskDelay(pdMS_TO_TICKS(18));
    }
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
    int saved_vol_before_mute_ = 75;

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
        i2c_master_bus_config_t i2c_bus_cfg = {
            .i2c_port = I2C_NUM_0,
            .sda_io_num = AUDIO_CODEC_I2C_SDA_PIN,
            .scl_io_num = AUDIO_CODEC_I2C_SCL_PIN,
            .clk_source = I2C_CLK_SRC_DEFAULT,
            .glitch_ignore_cnt = 7,
            .intr_priority = 0,
            .trans_queue_depth = 0,
            .flags = { .enable_internal_pullup = 1 },
        };
        ESP_ERROR_CHECK(i2c_new_master_bus(&i2c_bus_cfg, &i2c_bus_));
    }

    void InitializePm1() {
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
        if (keepalive_ticks_ >= 15 && pmic_) {
            keepalive_ticks_ = 0;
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

        if (flashlight_overlay_ != nullptr || morse_panel_ != nullptr || study_card_ != nullptr) return;
        auto state = Application::GetInstance().GetDeviceState();
        if (state == kDeviceStateIdle && timer_end_us_ == 0) {
            idle_seconds_++;
            if (idle_seconds_ == 8 && dim_level_ < 1) {
                dim_level_ = 1;
                GetBacklight()->SetBrightness(6);
                esp_wifi_set_ps(bt_enabled_ ? WIFI_PS_MIN_MODEM : WIFI_PS_MAX_MODEM);
            } else if (idle_seconds_ >= 18 && dim_level_ < 2) {
                dim_level_ = 2;
                GetBacklight()->SetBrightness(0);
                esp_wifi_set_ps(bt_enabled_ ? WIFI_PS_MIN_MODEM : WIFI_PS_MAX_MODEM);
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
        esp_timer_create_args_t timer_args = {
            .callback = [](void* arg) { static_cast<M5StackStickS3Board*>(arg)->UpdateTimerUiAndPowerSave(); },
            .arg = this,
            .dispatch_method = ESP_TIMER_TASK,
            .name = "sys_tick"
        };
        if (esp_timer_create(&timer_args, &power_save_timer_) == ESP_OK) {
            esp_timer_start_periodic(power_save_timer_, 1000000);
        }
    }
    void InitializeIrTx() {
        gpio_reset_pin(IR_RX_GPIO);
        gpio_set_direction(IR_RX_GPIO, GPIO_MODE_INPUT);
        gpio_pullup_en(IR_RX_GPIO);
        gpio_pulldown_dis(IR_RX_GPIO);

        rmt_tx_channel_config_t tx_cfg = {
            .gpio_num = IR_TX_GPIO,
            .clk_src = RMT_CLK_SRC_DEFAULT,
            .resolution_hz = 1000000,
            .mem_block_symbols = 128,
            .trans_queue_depth = 4,
            .flags = { .invert_out = false, .with_dma = false },
        };
        if (rmt_new_tx_channel(&tx_cfg, &ir_tx_chan_) == ESP_OK) {
            rmt_carrier_config_t carrier_cfg = { .frequency_hz = 38000, .duty_cycle = 0.33f, .flags = { .polarity_active_low = false } };
            rmt_apply_carrier(ir_tx_chan_, &carrier_cfg);
            rmt_copy_encoder_config_t copy_cfg = {};
            rmt_new_copy_encoder(&copy_cfg, &ir_copy_encoder_);
            rmt_enable(ir_tx_chan_);
        }
    }

    bool SendRawIr(const std::vector<rmt_symbol_word_t>& symbols) {
        if (!ir_tx_chan_ || !ir_copy_encoder_ || symbols.empty()) return false;
        rmt_transmit_config_t tx_config = { .loop_count = 0 };
        if (rmt_transmit(ir_tx_chan_, ir_copy_encoder_, symbols.data(), symbols.size() * sizeof(rmt_symbol_word_t), &tx_config) != ESP_OK) return false;
        rmt_tx_wait_all_done(ir_tx_chan_, pdMS_TO_TICKS(500));
        return true;
    }

    bool SendSamsungIr(uint16_t addr, uint16_t cmd) {
        std::vector<rmt_symbol_word_t> syms;
        syms.reserve(34);
        syms.push_back({.duration0 = 4500, .level0 = 1, .duration1 = 4500, .level1 = 0});
        uint32_t frame = ((uint32_t)addr) | ((uint32_t)cmd << 16);
        for (int i = 0; i < 32; i++) {
            uint16_t low_dur = (frame & (1UL << i)) ? 1690 : 560;
            syms.push_back({.duration0 = 560, .level0 = 1, .duration1 = low_dur, .level1 = 0});
        }
        syms.push_back({.duration0 = 560, .level0 = 1, .duration1 = 0, .level1 = 0});
        return SendRawIr(syms);
    }

    bool LearnAndSaveIr(const std::string& button_name) {
        gpio_reset_pin(IR_RX_GPIO);
        gpio_set_direction(IR_RX_GPIO, GPIO_MODE_INPUT);
        gpio_pullup_en(IR_RX_GPIO);
        gpio_pulldown_dis(IR_RX_GPIO);

        rmt_rx_channel_config_t rx_cfg = {
            .gpio_num = IR_RX_GPIO, .clk_src = RMT_CLK_SRC_DEFAULT, .resolution_hz = 1000000,
            .mem_block_symbols = 256, .flags = { .invert_in = false, .with_dma = false },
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
        rmt_receive_config_t recv_cfg = { .signal_range_min_ns = 3000, .signal_range_max_ns = 25000000 };
        rmt_receive(rx_chan, rx_buf.data(), rx_buf.size() * sizeof(rmt_symbol_word_t), &recv_cfg);

        rmt_rx_done_event_data_t rx_data;
        bool received = (xQueueReceive(rx_queue, &rx_data, pdMS_TO_TICKS(8000)) == pdTRUE);
        rmt_disable(rx_chan); rmt_del_channel(rx_chan); vQueueDelete(rx_queue);

        if (!received || rx_data.num_symbols < 6) return false;
        for (size_t i = 0; i < rx_data.num_symbols; i++) { rx_buf[i].level0 = !rx_buf[i].level0; rx_buf[i].level1 = !rx_buf[i].level1; }

        nvs_handle_t nvs;
        if (nvs_open("ir_codes", NVS_READWRITE, &nvs) != ESP_OK) return false;
        std::string key = button_name.substr(0, 15);
        esp_err_t err = nvs_set_blob(nvs, key.c_str(), rx_buf.data(), rx_data.num_symbols * sizeof(rmt_symbol_word_t));
        nvs_commit(nvs); nvs_close(nvs);
        return err == ESP_OK;
    }

    bool SendSavedIr(const std::string& button_name) {
        nvs_handle_t nvs;
        if (nvs_open("ir_codes", NVS_READONLY, &nvs) != ESP_OK) return false;
        std::string key = button_name.substr(0, 15);
        size_t blob_size = 0;
        if (nvs_get_blob(nvs, key.c_str(), nullptr, &blob_size) != ESP_OK || blob_size == 0) { nvs_close(nvs); return false; }
        std::vector<rmt_symbol_word_t> syms(blob_size / sizeof(rmt_symbol_word_t));
        nvs_get_blob(nvs, key.c_str(), syms.data(), &blob_size);
        nvs_close(nvs);
        return SendRawIr(syms);
    }
    void InitializeTools() {
        auto& mcp = McpServer::GetInstance();

        mcp.AddTool("self.ir.naucz", "Zapisz przycisk z pilota podczerwieni (TV, klimatyzacja, dekoder).",
            PropertyList({ Property("przycisk", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string name = props["przycisk"].value<std::string>();
                if (display_) display_->ShowNotification("Skieruj pilot i kliknij...", 8000);
                bool ok = LearnAndSaveIr(name);
                if (display_) display_->ShowNotification(ok ? "Zapisano pilot!" : "Nie wykryto IR", 2500);
                return ok ? ("Zapisano kod podczerwieni dla przycisku: " + name) : "Nie odebrano sygnalu z pilota w 8 sekund.";
            });

        mcp.AddTool("self.ir.wyslij", "Wyslij sygnal podczerwieni IR do TV Samsung lub zapisany przycisk (tv_power, tv_vol_up, tv_vol_down, tv_ch_up, tv_ch_down, tv_mute lub nazwa nauczonego przycisku).",
            PropertyList({ Property("przycisk", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string name = props["przycisk"].value<std::string>();
                if (SendSavedIr(name)) return "Wyslano zapisany sygnal IR: " + name;
                if (name == "tv_power")   { SendSamsungIr(0x0707, 0xFD02); return "Wyslano wlacz/wylacz TV Samsung."; }
                if (name == "tv_vol_up")  { SendSamsungIr(0x0707, 0xF807); return "Podglosniono TV Samsung."; }
                if (name == "tv_vol_down"){ SendSamsungIr(0x0707, 0xF40B); return "Sciszono TV Samsung."; }
                if (name == "tv_ch_up")   { SendSamsungIr(0x0707, 0xED12); return "Przelaczono kanal w gore TV Samsung."; }
                if (name == "tv_ch_down") { SendSamsungIr(0x0707, 0xEF10); return "Przelaczono kanal w dol TV Samsung."; }
                if (name == "tv_mute")    { SendSamsungIr(0x0707, 0xF00F); return "Wyciszono TV Samsung."; }
                return "Przycisk " + name + " nie jest jeszcze nauczony.";
            });

        mcp.AddTool("self.device.znajdz_mnie", "Uruchamia glosna 8-sekundowa syrene alarmowa i blyskanie ekranu.",
            PropertyList(),
            [this](const PropertyList& props) -> ReturnValue {
                Application::GetInstance().Schedule([this]() {
                    bool was_silent = s_silent_mode_global;
                    s_silent_mode_global = false;
                    AudioCodec* codec = GetAudioCodec();
                    int prev_vol = codec ? codec->output_volume() : 75;
                    if (codec) codec->SetOutputVolume(95);
                    if (display_) display_->ShowNotification("ALARM! TUTAJ JESTEM!", 8000);
                    const int sr = AUDIO_OUTPUT_SAMPLE_RATE;
                    std::vector<int16_t> tone(sr / 4);
                    for (int cycle = 0; cycle < 16; cycle++) {
                        GetBacklight()->SetBrightness((cycle % 2 == 0) ? 90 : 10);
                        int freq = (cycle % 2 == 0) ? 2600 : 3300;
                        int period = sr / freq;
                        for (size_t i = 0; i < tone.size(); i++) tone[i] = ((i % period) < (period / 2)) ? 20000 : -20000;
                        if (codec) codec->OutputData(tone);
                    }
                    GetBacklight()->SetBrightness(45);
                    if (codec) codec->SetOutputVolume(prev_vol);
                    s_silent_mode_global = was_silent;
                });
                return "Uruchomiono glosna syrene lokalizacyjna!";
            });

        mcp.AddTool("self.device.tryb_cichy", "Wlacza lub wylacza tryb cichy w szkole (tylko tekst na ekranie, zero dzwieku).",
            PropertyList(),
            [this](const PropertyList& props) -> ReturnValue {
                ToggleSilentMode();
                return s_silent_mode_global ? "Wlaczono tryb cichy. Odpowiadam tylko tekstem na ekranie." : "Wylaczono tryb cichy.";
            });

        mcp.AddTool("self.device.latarka", "Wlacza lub wylacza latarke / lampke na ekranie. tryb: biala, ciepla, fioletowa, sos, wylacz.",
            PropertyList({ Property("tryb", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string mode = props["tryb"].value<std::string>();
                DisplayLockGuard lock(display_);
                sos_mode_ = false;
                if (mode == "wylacz" || mode == "off") {
                    if (flashlight_overlay_) { lv_obj_del(flashlight_overlay_); flashlight_overlay_ = nullptr; }
                    GetBacklight()->SetBrightness(45);
                    return "Wylaczono latarke.";
                }
                if (!flashlight_overlay_) {
                    flashlight_overlay_ = lv_obj_create(lv_screen_active());
                    lv_obj_set_size(flashlight_overlay_, LV_HOR_RES, LV_VER_RES);
                    lv_obj_set_style_radius(flashlight_overlay_, 0, 0);
                    lv_obj_set_style_border_width(flashlight_overlay_, 0, 0);
                }
                if (mode == "ciepla" || mode == "warm") {
                    lv_obj_set_style_bg_color(flashlight_overlay_, lv_color_hex(0xFFB347), 0);
                    GetBacklight()->SetBrightness(75);
                    return "Wlaczono ciepla bursztynowa lampke nocna.";
                }
                if (mode == "fioletowa" || mode == "purple" || mode == "violet") {
                    lv_obj_set_style_bg_color(flashlight_overlay_, lv_color_hex(0x9D00FF), 0);
                    GetBacklight()->SetBrightness(80);
                    return "Wlaczono fioletowa lampke nastrojowa.";
                }
                if (mode == "sos") {
                    sos_mode_ = true;
                    lv_obj_set_style_bg_color(flashlight_overlay_, lv_color_hex(0xFF0000), 0);
                    GetBacklight()->SetBrightness(85);
                    return "Wlaczono swiatlo alarmowe SOS.";
                }
                lv_obj_set_style_bg_color(flashlight_overlay_, lv_color_hex(0xFFFFFF), 0);
                GetBacklight()->SetBrightness(85);
                return "Wlaczono jasna biala latarke.";
            });
        mcp.AddTool("self.device.budzik",
            "Ustawia alarm / budzik na konkretna godzine (zapisywany trwale w urzadzeniu, np. godzina=17, minuta=40, etykieta='Nauka').",
            PropertyList({
                Property("godzina", kPropertyTypeInteger),
                Property("minuta", kPropertyTypeInteger),
                Property("etykieta", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                int h = props["godzina"].value<int>();
                int m = props["minuta"].value<int>();
                std::string lbl = props["etykieta"].value<std::string>();
                if (h < 0 || h > 23 || m < 0 || m > 59) return "Podaj poprawna godzine (0-23) i minute (0-59).";
                int slot = -1;
                for (int i = 0; i < 4; i++) { if (!alarms_[i].active) { slot = i; break; } }
                if (slot == -1) slot = 0;
                alarms_[slot].active = true;
                alarms_[slot].hour = h;
                alarms_[slot].minute = m;
                alarms_[slot].last_triggered_yday = -1;
                snprintf(alarms_[slot].label, sizeof(alarms_[slot].label), "%s", lbl.c_str());
                SaveAlarmsToNvs();
                char buf[80];
                snprintf(buf, sizeof(buf), "Ustawiono alarm %s na %02d:%02d.", lbl.c_str(), h, m);
                if (display_) display_->ShowNotification(buf, 3000);
                return std::string(buf);
            });

        mcp.AddTool("self.device.budzik_lista",
            "Sprawdza zapisane alarmy / budziki lub usuwa wszystkie gdy wyczysc=true.",
            PropertyList({ Property("wyczysc", kPropertyTypeBoolean) }),
            [this](const PropertyList& props) -> ReturnValue {
                if (props["wyczysc"].value<bool>()) {
                    for (int i = 0; i < 4; i++) alarms_[i].active = false;
                    SaveAlarmsToNvs();
                    return "Usunieto wszystkie zapisane budziki.";
                }
                std::string res;
                for (int i = 0; i < 4; i++) {
                    if (alarms_[i].active) {
                        char b[48];
                        snprintf(b, sizeof(b), "%02d:%02d (%s), ", alarms_[i].hour, alarms_[i].minute, alarms_[i].label);
                        res += b;
                    }
                }
                return res.empty() ? "Nie masz obecnie zadnych ustawionych budzikow." : ("Aktywne alarmy: " + res);
            });

        mcp.AddTool("self.device.minutnik",
            "Ustawia minutnik z paskiem odliczania pod paskiem statusu (czas w sekundach, np. 15 dla 15 sekund, 60 dla 1 minuty, 0 aby anulowac).",
            PropertyList({ Property("sekundy", kPropertyTypeInteger) }),
            [this](const PropertyList& props) -> ReturnValue {
                int secs = props["sekundy"].value<int>();
                if (secs <= 0) {
                    timer_end_us_ = 0; timer_total_sec_ = 0;
                    if (display_) { DisplayLockGuard lock(display_); if (timer_panel_) { lv_obj_del(timer_panel_); timer_panel_ = nullptr; timer_bar_ = nullptr; timer_label_ = nullptr; } }
                    return "Anulowano minutnik.";
                }
                if (secs > 7200) secs = 7200;
                timer_total_sec_ = secs;
                timer_end_us_ = esp_timer_get_time() + (int64_t)secs * 1000000LL;
                return "Ustawiono odliczanie na " + std::to_string(secs) + " sekund.";
            });

        mcp.AddTool("self.device.pomodoro",
            "Uruchamia sesje nauki Pomodoro z paskiem postepu (podaj liczbe minut, domyslnie 25 minut nauki).",
            PropertyList({ Property("minuty", kPropertyTypeInteger) }),
            [this](const PropertyList& props) -> ReturnValue {
                int mins = props["minuty"].value<int>();
                if (mins <= 0) mins = 25;
                if (mins > 120) mins = 120;
                timer_total_sec_ = mins * 60;
                timer_end_us_ = esp_timer_get_time() + (int64_t)timer_total_sec_ * 1000000LL;
                if (display_) display_->ShowNotification(("POMODORO: " + std::to_string(mins) + " MIN").c_str(), 2500);
                return "Uruchomiono sesje nauki Pomodoro na " + std::to_string(mins) + " minut.";
            });

        mcp.AddTool("self.device.mors",
            "Koduje lub odkodowuje wiadomosc kodem Morse'a na ekranie z dzwiekiem telegrafu. tryb: zakoduj, odkoduj, zamknij.",
            PropertyList({
                Property("tryb", kPropertyTypeString),
                Property("tekst", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string mode = props["tryb"].value<std::string>();
                std::string txt = props["tekst"].value<std::string>();
                if (mode == "zamknij" || mode == "off") {
                    DisplayLockGuard lock(display_);
                    if (morse_panel_) { lv_obj_del(morse_panel_); morse_panel_ = nullptr; }
                    return "Zamknieto okno kodu Morse'a.";
                }
                std::string out;
                if (mode == "odkoduj" || mode == "decode") {
                    std::string token;
                    for (size_t i = 0; i <= txt.size(); i++) {
                        char c = (i < txt.size()) ? txt[i] : ' ';
                        if (c == '.' || c == '-') token += c;
                        else {
                            if (!token.empty()) { out += MorseToChar(token); token.clear(); }
                            if (c == '/') out += ' ';
                        }
                    }
                } else {
                    for (char c : txt) {
                        if (c == ' ') out += " / ";
                        else {
                            const char* m = CharToMorse(c);
                            if (m) { if (!out.empty() && out.back() != ' ') out += ' '; out += m; }
                        }
                    }
                }
                if (display_) {
                    DisplayLockGuard lock(display_);
                    if (!morse_panel_) {
                        morse_panel_ = lv_obj_create(lv_screen_active());
                        lv_obj_set_size(morse_panel_, 126, 150);
                        lv_obj_center(morse_panel_);
                        lv_obj_set_style_bg_color(morse_panel_, lv_color_hex(0x0F172A), 0);
                        lv_obj_set_style_border_color(morse_panel_, lv_color_hex(0x38BDF8), 0);
                        lv_obj_set_style_border_width(morse_panel_, 2, 0);
                    }
                    lv_obj_clean(morse_panel_);
                    lv_obj_t* lbl = lv_label_create(morse_panel_);
                    lv_obj_set_width(lbl, 114);
                    lv_label_set_long_mode(lbl, LV_LABEL_LONG_WRAP);
                    lv_obj_set_style_text_color(lbl, lv_color_hex(0x38BDF8), 0);
                    lv_label_set_text(lbl, out.c_str());
                    lv_obj_center(lbl);
                }
                if (!s_silent_mode_global && mode != "odkoduj") {
                    std::string morse_copy = out;
                    Application::GetInstance().Schedule([this, morse_copy]() {
                        AudioCodec* codec = GetAudioCodec();
                        if (!codec) return;
                        const int sr = AUDIO_OUTPUT_SAMPLE_RATE;
                        int period = sr / 750;
                        std::vector<int16_t> dit(sr / 14), dah(sr / 5), pause(sr / 14);
                        for (size_t i = 0; i < dit.size(); i++) dit[i] = ((i % period) < (period / 2)) ? 16000 : -16000;
                        for (size_t i = 0; i < dah.size(); i++) dah[i] = ((i % period) < (period / 2)) ? 16000 : -16000;
                        for (char mc : morse_copy) {
                            if (mc == '.') { codec->OutputData(dit); codec->OutputData(pause); }
                            else if (mc == '-') { codec->OutputData(dah); codec->OutputData(pause); }
                            else { vTaskDelay(pdMS_TO_TICKS(140)); }
                        }
                    });
                }
                return (mode == "odkoduj" ? "Odkodowana wiadomosc: " : "Zakodowano na ekranie: ") + out;
            });
        mcp.AddTool("self.device.stoper",
            "Stoper / miernik czasu treningu lub arkusza (akcja: start, stop, wynik, zeruj).",
            PropertyList({ Property("akcja", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string act = props["akcja"].value<std::string>();
                int64_t now = esp_timer_get_time();
                if (act == "start") {
                    if (stopwatch_start_us_ == 0) stopwatch_start_us_ = now;
                    PlayShortClickBeep();
                    return "Stoper uruchomiony.";
                }
                if (act == "stop") {
                    if (stopwatch_start_us_ > 0) {
                        stopwatch_accum_us_ += (now - stopwatch_start_us_);
                        stopwatch_start_us_ = 0;
                    }
                    PlayShortClickBeep();
                }
                if (act == "zeruj" || act == "reset") {
                    stopwatch_start_us_ = 0;
                    stopwatch_accum_us_ = 0;
                    return "Stoper wyzerowany.";
                }
                int64_t total_us = stopwatch_accum_us_ + (stopwatch_start_us_ > 0 ? (now - stopwatch_start_us_) : 0);
                int total_sec = (int)(total_us / 1000000LL);
                int tenths = (int)((total_us % 1000000LL) / 100000LL);
                char buf[48];
                snprintf(buf, sizeof(buf), "Czas stopera: %d min %d,%d sek.", total_sec / 60, total_sec % 60, tenths);
                if (display_) display_->ShowNotification(buf, 3000);
                return std::string(buf);
            });

        mcp.AddTool("self.device.oddech",
            "Uruchamia 32-sekundowe cwiczenie oddechowe antystresowe 4-4-4-4 z wizualizacja na ekranie.",
            PropertyList(),
            [this](const PropertyList& props) -> ReturnValue {
                Application::GetInstance().Schedule([this]() {
                    if (!display_) return;
                    const char* steps[4] = { "WDECH (4s)...", "ZATRZYMAJ (4s)...", "WYDECH (4s)...", "PAUZA (4s)..." };
                    for (int round = 0; round < 2; round++) {
                        for (int s = 0; s < 4; s++) {
                            display_->ShowNotification(steps[s], 3900);
                            PlayShortClickBeep();
                            vTaskDelay(pdMS_TO_TICKS(4000));
                        }
                    }
                    display_->ShowNotification("SWIETNIE! PELEN SPOKOJ!", 3000);
                });
                return "Rozpoczynam cwiczenie oddechowe cztery cztery cztery cztery na ekranie.";
            });

        mcp.AddTool("self.device.karta_nauki",
            "Wyswietla na ekranie przewijana karte nauki / teleprompter ze wzorem, sciaga lub definicja (tryb: pokaz lub zamknij).",
            PropertyList({
                Property("tryb", kPropertyTypeString),
                Property("tresc", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string mode = props["tryb"].value<std::string>();
                DisplayLockGuard lock(display_);
                if (mode == "zamknij" || mode == "off") {
                    if (study_card_) { lv_obj_del(study_card_); study_card_ = nullptr; }
                    return "Zamknieto karte nauki.";
                }
                std::string txt = props["tresc"].value<std::string>();
                if (!study_card_) {
                    study_card_ = lv_obj_create(lv_screen_active());
                    lv_obj_set_size(study_card_, 126, 155);
                    lv_obj_center(study_card_);
                    lv_obj_set_style_bg_color(study_card_, lv_color_hex(0x1E1B4B), 0);
                    lv_obj_set_style_border_color(study_card_, lv_color_hex(0xA855F7), 0);
                    lv_obj_set_style_border_width(study_card_, 2, 0);
                }
                lv_obj_clean(study_card_);
                lv_obj_t* lbl = lv_label_create(study_card_);
                lv_obj_set_width(lbl, 112);
                lv_label_set_long_mode(lbl, LV_LABEL_LONG_SCROLL_CIRCULAR);
                lv_obj_set_style_text_color(lbl, lv_color_hex(0xF8FAFC), 0);
                lv_label_set_text(lbl, txt.c_str());
                lv_obj_center(lbl);
                return "Wyswietlono karte nauki na ekranie.";
            });

        mcp.AddTool("self.device.szum_relaks", "Odtwarza kojacy szum do nauki lub zasypiania przez podana liczbe sekund (od 5 do 120).",
            PropertyList({ Property("sekundy", kPropertyTypeInteger) }),
            [this](const PropertyList& props) -> ReturnValue {
                int secs = props["sekundy"].value<int>();
                if (secs < 5) secs = 5;
                if (secs > 120) secs = 120;
                Application::GetInstance().Schedule([this, secs]() {
                    AudioCodec* codec = GetAudioCodec();
                    const int sr = AUDIO_OUTPUT_SAMPLE_RATE;
                    std::vector<int16_t> noise(sr / 2);
                    int16_t last = 0;
                    for (int step = 0; step < secs * 2; step++) {
                        for (size_t i = 0; i < noise.size(); i++) {
                            int16_t white = (int16_t)((rand() % 6000) - 3000);
                            last = (int16_t)((last * 7 + white) / 8);
                            noise[i] = last;
                        }
                        if (codec) codec->OutputData(noise);
                    }
                });
                return "Wlaczono kojacy szum na " + std::to_string(secs) + " sekund.";
            });

        mcp.AddTool("self.device.losuj", "Sprzetowy generator liczb losowych (np. rzut kostka 1-6, losowanie numeru z dziennika 1-35).",
            PropertyList({
                Property("od", kPropertyTypeInteger),
                Property("do", kPropertyTypeInteger)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                int a = props["od"].value<int>();
                int b = props["do"].value<int>();
                if (b < a) { int t = a; a = b; b = t; }
                int val = a + (int)(esp_random() % (uint32_t)(b - a + 1));
                PlayShortClickBeep();
                if (display_) display_->ShowNotification(("Wylosowano: " + std::to_string(val)).c_str(), 3000);
                return "Wylosowana liczba to: " + std::to_string(val);
            });

        mcp.AddTool("self.device.status",
            "Podaje pelny status urzadzenia: poziom baterii, prognoze czasu pracy/ladowania, stan Bluetooth, budziki, minutnik i tryb cichy.",
            PropertyList(),
            [this](const PropertyList& props) -> ReturnValue {
                int lvl = 0; bool chg = false, dis = false;
                GetBatteryLevel(lvl, chg, dis);
                int active_alarms = 0;
                for (int i = 0; i < 4; i++) if (alarms_[i].active) active_alarms++;
                std::string s = "Bateria " + std::to_string(lvl) + " procent. ";
                if (chg) {
                    int mins_left = ((100 - lvl) * 55) / 100;
                    s += "Trwa ladowanie (do pelna zostalo okolo " + std::to_string(mins_left) + " minut). ";
                } else {
                    int max_mins = bt_enabled_ ? 340 : 480;
                    int mins_rem = (lvl * max_mins) / 100;
                    s += "Szacowany czas pracy to okolo " + std::to_string(mins_rem / 60) + " godz. i " + std::to_string(mins_rem % 60) + " min. ";
                }
                s += bt_enabled_ ? (s_ble_conn_handle != BLE_HS_CONN_HANDLE_NONE ? ("Bluetooth polaczony z " + std::string(s_peer_device_name) + ". ") : "Bluetooth wlaczony. ") : "Bluetooth wylaczony. ";
                s += "Aktywne budziki: " + std::to_string(active_alarms) + ". ";
                if (s_silent_mode_global) s += "Wlaczony tryb cichy.";
                return s;
            });

        mcp.AddTool("self.device.bateria", "Sprawdza poziom baterii oraz szacowany czas pracy lub czas do pelnego naladowania.",
            PropertyList(),
            [this](const PropertyList& props) -> ReturnValue {
                int lvl = 0; bool chg = false, dis = false;
                if (!GetBatteryLevel(lvl, chg, dis)) return "Nie udalo sie odczytac poziomu baterii.";
                if (chg) {
                    int mins_left = ((100 - lvl) * 55) / 100;
                    if (mins_left < 1 && lvl < 100) mins_left = 1;
                    return "Poziom baterii wynosi " + std::to_string(lvl) + " procent. Urzadzenie jest teraz ladowane, do pelnego naladowania zostalo okolo " + std::to_string(mins_left) + " minut.";
                }
                int max_mins = bt_enabled_ ? 340 : 480;
                int mins_rem = (lvl * max_mins) / 100;
                return "Poziom baterii wynosi " + std::to_string(lvl) + " procent. Przy obecnym trybie oszczedzania energii wystarczy na okolo " + std::to_string(mins_rem / 60) + " godzin i " + std::to_string(mins_rem % 60) + " minut pracy.";
            });
        mcp.AddTool("self.bluetooth.zasilanie",
            "Wlacza lub wylacza modul Bluetooth w urzadzeniu (stan: wlacz lub wylacz). Wylaczenie oszczedza baterie.",
            PropertyList({ Property("stan", kPropertyTypeString) }),
            [this](const PropertyList& props) -> ReturnValue {
                std::string st = props["stan"].value<std::string>();
                if (st == "wlacz" || st == "on") {
                    SetBluetoothPower(true);
                    return "Wlaczono Bluetooth. Na ekranie widoczny jest status Nieswiszczuk.";
                }
                SetBluetoothPower(false);
                return "Wylaczono Bluetooth dla oszczedzania baterii.";
            });

        mcp.AddTool("self.bluetooth.status", "Sprawdza czy Bluetooth jest wlaczony oraz nazwe sparowanego telefonu.",
            PropertyList(),
            [this](const PropertyList& props) -> ReturnValue {
                if (!bt_enabled_) return "Bluetooth jest teraz wylaczony. Powiedz Wlacz Bluetooth, aby go uruchomic.";
                if (s_ble_conn_handle == BLE_HS_CONN_HANDLE_NONE) return "Bluetooth jest wlaczony (widoczny jako Nieswiszczuk), ale zaden telefon nie jest jeszcze podlaczony.";
                return std::string("Bluetooth wlaczony i polaczony z urzadzeniem ") + s_peer_device_name + " (" + s_peer_addr_str + ").";
            });

        mcp.AddTool("self.bluetooth.pilot",
            "Pilot Mysz/Klawiatura Bluetooth (Nieswiszczuk). akcja: zdjecie, nagrywaj, zakoncz_nagrywanie, pauza, nastepny, poprzedni, glosniej, ciszej, tiktok_nastepny, tiktok_poprzedni, tiktok_polub, wpisz_tekst (podaj zapytanie), wstecz.",
            PropertyList({
                Property("akcja", kPropertyTypeString),
                Property("zapytanie", kPropertyTypeString)
            }),
            [this](const PropertyList& props) -> ReturnValue {
                if (!bt_enabled_) {
                    SetBluetoothPower(true);
                    return "Wlaczylem Bluetooth Nieswiszczuk. Polacz teraz telefon w ustawieniach Bluetooth.";
                }
                if (s_ble_conn_handle == BLE_HS_CONN_HANDLE_NONE) {
                    return "Telefon nie jest polaczony przez Bluetooth. Wybierz Nieswiszczuk w ustawieniach Bluetooth telefonu.";
                }
                std::string act = props["akcja"].value<std::string>();
                std::string query = props["zapytanie"].value<std::string>();
                if (act == "pauza" || act == "play_pause")  { SendBleConsumerKey(0x00CD); return "Przelaczono odtwarzanie/pauze."; }
                if (act == "nastepny" || act == "next")     { SendBleConsumerKey(0x00B5); return "Nastepny utwor."; }
                if (act == "poprzedni" || act == "prev")    { SendBleConsumerKey(0x00B6); return "Poprzedni utwor."; }
                if (act == "zdjecie" || act == "nagrywaj" || act == "zakoncz_nagrywanie" || act == "glosniej") {
                    SendBleConsumerKey(0x00E9);
                    return "Wyslano sygnal aparatu / glosniej do " + std::string(s_peer_device_name) + ".";
                }
                if (act == "ciszej")                        { SendBleConsumerKey(0x00EA); return "Sciszono telefon."; }
                if (act == "tiktok_nastepny")               { SendBleMouseScroll(true); return "Przewinieto na kolejny filmik."; }
                if (act == "tiktok_poprzedni")              { SendBleMouseScroll(false); return "Przewinieto na poprzedni filmik."; }
                if (act == "tiktok_polub")                  { SendBleMouseDoubleClick(); return "Polubiono filmik."; }
                if (act == "wpisz_tekst" || act == "tiktok_szukaj") { SendBleTypeText(query); return "Wpisano tekst: " + query; }
                if (act == "wstecz")                        { SendBleConsumerKey(0x0224); return "Cofnieto ekran w telefonie."; }
                return "Nieznana akcja pilota Bluetooth: " + act;
            });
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
            idle_seconds_ = 0; dim_level_ = 0; sos_mode_ = false;
            if (flashlight_overlay_ || morse_panel_ || study_card_) {
                DisplayLockGuard lock(display_);
                if (flashlight_overlay_) { lv_obj_del(flashlight_overlay_); flashlight_overlay_ = nullptr; }
                if (morse_panel_) { lv_obj_del(morse_panel_); morse_panel_ = nullptr; }
                if (study_card_) { lv_obj_del(study_card_); study_card_ = nullptr; }
                GetBacklight()->SetBrightness(45);
                return;
            }
            GetBacklight()->SetBrightness(45);
            auto& app = Application::GetInstance();
            if (app.GetDeviceState() == kDeviceStateStarting && !WifiManager::GetInstance().IsConnected()) {
                EnterWifiConfigMode();
            }
            app.ToggleChatState();
        });

        user_button_.OnClick([this]() {
            idle_seconds_ = 0; dim_level_ = 0;
            GetBacklight()->SetBrightness(45);
            if (bt_enabled_ && s_ble_conn_handle != BLE_HS_CONN_HANDLE_NONE) {
                SendBleConsumerKey(0x00E9);
                PlayShortClickBeep();
                if (display_) display_->ShowNotification("BT: Zdjecie / Klik!", 1500);
                return;
            }
            AudioCodec* codec = GetAudioCodec();
            if (codec && !s_silent_mode_global) {
                codec->SetOutputVolume(75);
                PlayShortClickBeep();
            }
        });

        user_button_.OnDoubleClick([this]() {
            idle_seconds_ = 0; dim_level_ = 0; sos_mode_ = false;
            DisplayLockGuard lock(display_);
            if (flashlight_overlay_) {
                lv_obj_del(flashlight_overlay_);
                flashlight_overlay_ = nullptr;
                GetBacklight()->SetBrightness(45);
            } else {
                flashlight_overlay_ = lv_obj_create(lv_screen_active());
                lv_obj_set_size(flashlight_overlay_, LV_HOR_RES, LV_VER_RES);
                lv_obj_set_style_radius(flashlight_overlay_, 0, 0);
                lv_obj_set_style_border_width(flashlight_overlay_, 0, 0);
                lv_obj_set_style_bg_color(flashlight_overlay_, lv_color_hex(0xFFB347), 0);
                GetBacklight()->SetBrightness(75);
            }
        });

        user_button_.OnLongPress([this]() { ToggleSilentMode(); });
        user_button_.OnMultipleClick([this]() { ToggleSilentMode(); }, 3);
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
        LoadAlarmsFromNvs();
        InitializeTools();
        InitializeSystemTimer();
        esp_wifi_set_ps(WIFI_PS_MIN_MODEM);
        esp_wifi_set_max_tx_power(48);
        GetBacklight()->SetBrightness(45);
    }

    virtual AudioCodec* GetAudioCodec() override {
        static Sticks3AudioCodec audio_codec(
            i2c_bus_, I2C_NUM_0, AUDIO_INPUT_SAMPLE_RATE, AUDIO_OUTPUT_SAMPLE_RATE,
            AUDIO_I2S_GPIO_MCLK, AUDIO_I2S_GPIO_BCLK, AUDIO_I2S_GPIO_WS, AUDIO_I2S_GPIO_DOUT, AUDIO_I2S_GPIO_DIN,
            AUDIO_CODEC_GPIO_PA, AUDIO_CODEC_ES8311_ADDR, false);
        return &audio_codec;
    }

    virtual Display* GetDisplay() override { return display_; }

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
