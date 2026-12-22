/*
 * nmms_json_io.c — Strict UTF-8 validation, Lean-exact prescan, and JSON serializers.
 */

#include "nmms_internal.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool nmms_valid_utf8(const char *s, size_t len) {
    size_t i = 0;
    while (i < len) {
        unsigned char c = (unsigned char)s[i];
        if (c <= 0x7fu) {
            i += 1u;
        } else if (c >= 0xc2u && c <= 0xdfu) {
            if (i + 1u >= len || ((unsigned char)s[i + 1u] & 0xc0u) != 0x80u) {
                return false;
            }
            i += 2u;
        } else if (c >= 0xe0u && c <= 0xefu) {
            if (i + 2u >= len) {
                return false;
            }
            unsigned char b1 = (unsigned char)s[i + 1u];
            unsigned char b2 = (unsigned char)s[i + 2u];
            if ((b1 & 0xc0u) != 0x80u || (b2 & 0xc0u) != 0x80u) {
                return false;
            }
            if ((c == 0xe0u && b1 < 0xa0u) || (c == 0xedu && b1 >= 0xa0u)) {
                return false;
            }
            i += 3u;
        } else if (c >= 0xf0u && c <= 0xf4u) {
            if (i + 3u >= len) {
                return false;
            }
            unsigned char b1 = (unsigned char)s[i + 1u];
            unsigned char b2 = (unsigned char)s[i + 2u];
            unsigned char b3 = (unsigned char)s[i + 3u];
            if ((b1 & 0xc0u) != 0x80u || (b2 & 0xc0u) != 0x80u || (b3 & 0xc0u) != 0x80u) {
                return false;
            }
            if ((c == 0xf0u && b1 < 0x90u) || (c == 0xf4u && b1 >= 0x90u)) {
                return false;
            }
            i += 4u;
        } else {
            return false;
        }
    }
    return true;
}

void nmms_utf8_trunc(char *buf) {
    if (buf == NULL) {
        return;
    }
    size_t len = strlen(buf);
    if (len == 0u) {
        return;
    }
    size_t i = len - 1u;
    while (i > 0u && ((unsigned char)buf[i] & 0xc0u) == 0x80u) {
        i--;
    }
    unsigned char lead = (unsigned char)buf[i];
    size_t need = 0u;
    if ((lead & 0x80u) == 0x00u) {
        need = 1u;
    } else if ((lead & 0xe0u) == 0xc0u) {
        need = 2u;
    } else if ((lead & 0xf0u) == 0xe0u) {
        need = 3u;
    } else if ((lead & 0xf8u) == 0xf0u) {
        need = 4u;
    }
    if (need == 0u || len - i < need) {
        buf[i] = '\0';
    }
}

static int hex_val(unsigned char b) {
    if (b >= '0' && b <= '9') {
        return (int)(b - '0');
    }
    if (b >= 'A' && b <= 'F') {
        return (int)(b - 'A' + 10);
    }
    if (b >= 'a' && b <= 'f') {
        return (int)(b - 'a' + 10);
    }
    return -1;
}

static int unicode_escape_at(const char *s, size_t len, size_t i, uint32_t *out) {
    if (i + 5u >= len || s[i] != '\\' || s[i + 1u] != 'u') {
        return 0;
    }
    uint32_t v = 0;
    for (size_t k = 0; k < 4u; k++) {
        int d = hex_val((unsigned char)s[i + 2u + k]);
        if (d < 0) {
            return 0;
        }
        v = (v << 4) | (uint32_t)d;
    }
    *out = v;
    return 1;
}

static int prescan_string_escape(const char *s, size_t len, size_t i,
                                 size_t *skip, char *err, size_t err_cap) {
    uint32_t c = 0;
    if (!unicode_escape_at(s, len, i, &c)) {
        *skip = 1u;
        return 0;
    }
    if (c < 0xd800u || c > 0xdfffu) {
        *skip = 5u;
        return 0;
    }
    if (c >= 0xdc00u) {
        snprintf(err, err_cap, "unpaired UTF-16 surrogate escape \\u%04" PRIX32 " in a JSON string",
                 c);
        return -1;
    }
    uint32_t d = 0;
    if (unicode_escape_at(s, len, i + 6u, &d) && d >= 0xdc00u && d <= 0xdfffu) {
        *skip = 11u;
        return 0;
    }
    snprintf(err, err_cap, "unpaired UTF-16 surrogate escape \\u%04" PRIX32 " in a JSON string", c);
    return -1;
}

int nmms_prescan(const char *s, size_t len, size_t max_depth, char *err, size_t err_cap) {
    size_t depth = 0, num_len = 0, exp_digits = 0, skip = 0;
    bool in_exp = false, in_str = false;

    for (size_t i = 0; i < len; i++) {
        if (skip > 0u) {
            skip--;
            continue;
        }
        unsigned char b = (unsigned char)s[i];
        bool is_num_byte = (b >= '0' && b <= '9') || b == '+' || b == '-'
                           || b == '.' || b == 'e' || b == 'E';
        if (!in_str && is_num_byte) {
            num_len++;
            if (b == 'e' || b == 'E') {
                in_exp = true;
                exp_digits = 0u;
            } else if (in_exp && b >= '0' && b <= '9') {
                exp_digits++;
            }
            if (num_len > 100u || exp_digits > 2u) {
                snprintf(err, err_cap,
                         "a number longer than 100 characters or with an exponent "
                         "of more than two digits");
                return -1;
            }
            continue;
        }
        num_len = 0u;
        in_exp = false;
        exp_digits = 0u;
        if (in_str) {
            if (b == '\\') {
                if (prescan_string_escape(s, len, i, &skip, err, err_cap) != 0) {
                    return -1;
                }
            } else if (b == '"') {
                in_str = false;
            }
        } else if (b == '"') {
            in_str = true;
        } else if (b == '{' || b == '[') {
            depth++;
            if (depth > max_depth) {
                snprintf(err, err_cap, "nesting deeper than --max-depth %zu", max_depth);
                return -1;
            }
        } else if ((b == '}' || b == ']') && depth > 0u) {
            depth--;
        }
    }
    return 0;
}

void nmms_json_write(const nmms_json_t *j, nmms_buf_t *out) {
    switch (j->type) {
    case NMMS_J_NULL:
        nmms_buf_put(out, "null", 4u);
        break;
    case NMMS_J_BOOL:
        nmms_buf_puts(out, j->bval ? "true" : "false");
        break;
    case NMMS_J_NUM:
        nmms_buf_put(out, j->sval.data, j->sval.len);
        break;
    case NMMS_J_STR:
        nmms_buf_put_json_str(out, j->sval.data, j->sval.len);
        break;
    case NMMS_J_ARR:
        nmms_buf_putc(out, '[');
        for (size_t i = 0; i < j->len; i++) {
            if (i > 0u) {
                nmms_buf_putc(out, ',');
            }
            nmms_json_write(j->items[i], out);
        }
        nmms_buf_putc(out, ']');
        break;
    case NMMS_J_OBJ:
        nmms_buf_putc(out, '{');
        for (size_t i = 0; i < j->len; i++) {
            if (i > 0u) {
                nmms_buf_putc(out, ',');
            }
            nmms_buf_put_json_str(out, j->kvs[i].key.data, j->kvs[i].key.len);
            nmms_buf_putc(out, ':');
            nmms_json_write(j->kvs[i].val, out);
        }
        nmms_buf_putc(out, '}');
        break;
    }
}

static int kv_cmp(const void *pa, const void *pb) {
    const nmms_jkv_t *a = (const nmms_jkv_t *)pa;
    const nmms_jkv_t *b = (const nmms_jkv_t *)pb;
    size_t m = (a->key.len < b->key.len) ? a->key.len : b->key.len;
    int r = (m > 0u) ? memcmp(a->key.data, b->key.data, m) : 0;
    if (r != 0) {
        return r;
    }
    return (a->key.len < b->key.len) ? -1 : ((a->key.len > b->key.len) ? 1 : 0);
}

typedef struct {
    bool neg;
    const char *int_p;
    size_t int_len;
    const char *frac_p;
    size_t frac_len;
    long net_exp;
} canon_num_t;

static int parse_canon_num(nmms_str_t raw, canon_num_t *cn) {
    memset(cn, 0, sizeof(*cn));
    size_t i = 0;
    if (i < raw.len && raw.data[i] == '-') {
        cn->neg = true;
        i++;
    }
    cn->int_p = raw.data + i;
    while (i < raw.len && raw.data[i] >= '0' && raw.data[i] <= '9') {
        i++;
    }
    cn->int_len = (size_t)((raw.data + i) - cn->int_p);
    if (cn->int_len == 0u) {
        return -1;
    }
    if (i < raw.len && raw.data[i] == '.') {
        i++;
        cn->frac_p = raw.data + i;
        while (i < raw.len && raw.data[i] >= '0' && raw.data[i] <= '9') {
            i++;
        }
        cn->frac_len = (size_t)((raw.data + i) - cn->frac_p);
        if (cn->frac_len == 0u || cn->frac_len > 1000000u) {
            return -1;
        }
    }
    long exp_val = 0;
    if (i < raw.len && (raw.data[i] == 'e' || raw.data[i] == 'E')) {
        i++;
        bool eneg = false;
        if (i < raw.len && (raw.data[i] == '+' || raw.data[i] == '-')) {
            eneg = (raw.data[i] == '-');
            i++;
        }
        size_t estart = i;
        while (i < raw.len && raw.data[i] >= '0' && raw.data[i] <= '9') {
            if (exp_val < 1000000L) {
                exp_val = exp_val * 10L + (long)(raw.data[i] - '0');
            }
            i++;
        }
        if (i == estart) {
            return -1;
        }
        if (eneg) {
            exp_val = -exp_val;
        }
    }
    if (i != raw.len) {
        return -1;
    }
    cn->net_exp = exp_val - (long)cn->frac_len;
    return (cn->net_exp >= 0L && cn->net_exp <= 1000L) ? 0 : -1;
}

static int write_canonical_int(nmms_str_t raw, nmms_buf_t *out, char *err) {
    canon_num_t cn;
    if (parse_canon_num(raw, &cn) != 0) {
        snprintf(err, NMMS_ERR_CAP, "only integer numbers can be hashed canonically");
        return -1;
    }
    size_t iz = 0;
    while (iz < cn.int_len && cn.int_p[iz] == '0') {
        iz++;
    }
    size_t fz = 0;
    while (fz < cn.frac_len && cn.frac_p[fz] == '0') {
        fz++;
    }
    if (iz == cn.int_len && fz == cn.frac_len) {
        nmms_buf_putc(out, '0');
        return 0;
    }
    if (cn.neg) {
        nmms_buf_putc(out, '-');
    }
    if (iz < cn.int_len) {
        nmms_buf_put(out, cn.int_p + iz, cn.int_len - iz);
        if (cn.frac_len > 0u) {
            nmms_buf_put(out, cn.frac_p, cn.frac_len);
        }
    } else {
        nmms_buf_put(out, cn.frac_p + fz, cn.frac_len - fz);
    }
    for (long z = 0; z < cn.net_exp; z++) {
        nmms_buf_putc(out, '0');
    }
    return 0;
}

int nmms_json_write_canonical(nmms_arena_t *a, const nmms_json_t *j, nmms_buf_t *out, char *err) {
    switch (j->type) {
    case NMMS_J_NULL:
        nmms_buf_put(out, "null", 4u);
        return 0;
    case NMMS_J_BOOL:
        nmms_buf_puts(out, j->bval ? "true" : "false");
        return 0;
    case NMMS_J_NUM:
        return write_canonical_int(j->sval, out, err);
    case NMMS_J_STR:
        nmms_buf_put_json_str(out, j->sval.data, j->sval.len);
        return 0;
    case NMMS_J_ARR:
        nmms_buf_putc(out, '[');
        for (size_t i = 0; i < j->len; i++) {
            if (i > 0u) {
                nmms_buf_putc(out, ',');
            }
            if (nmms_json_write_canonical(a, j->items[i], out, err) != 0) {
                return -1;
            }
        }
        nmms_buf_putc(out, ']');
        return 0;
    case NMMS_J_OBJ: {
        nmms_arena_mark_t mark = nmms_arena_mark(a);
        nmms_jkv_t *sorted = NULL;
        if (j->len > 0u) {
            sorted = (nmms_jkv_t *)nmms_arena_calloc(a, j->len, sizeof(nmms_jkv_t));
            if (sorted == NULL) {
                snprintf(err, NMMS_ERR_CAP, "out of memory");
                return -1;
            }
            memcpy(sorted, j->kvs, j->len * sizeof(nmms_jkv_t));
            qsort(sorted, j->len, sizeof(nmms_jkv_t), kv_cmp);
        }
        nmms_buf_putc(out, '{');
        for (size_t i = 0; i < j->len; i++) {
            if (i > 0u) {
                nmms_buf_putc(out, ',');
            }
            nmms_buf_put_json_str(out, sorted[i].key.data, sorted[i].key.len);
            nmms_buf_putc(out, ':');
            if (nmms_json_write_canonical(a, sorted[i].val, out, err) != 0) {
                nmms_arena_reset(a, mark);
                return -1;
            }
        }
        nmms_buf_putc(out, '}');
        nmms_arena_reset(a, mark);
        return 0;
    }
    }
    return -1;
}
