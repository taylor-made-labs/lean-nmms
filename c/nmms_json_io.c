/*
 * nmms_json_io.c — Strict UTF-8 validation, Lean-exact prescan, and JSON serializers.
 */

#include "nmms_internal.h"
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
        snprintf(err, err_cap, "unpaired UTF-16 surrogate escape \\u%04X in a JSON string", c);
        return -1;
    }
    uint32_t d = 0;
    if (unicode_escape_at(s, len, i + 6u, &d) && d >= 0xdc00u && d <= 0xdfffu) {
        *skip = 11u;
        return 0;
    }
    snprintf(err, err_cap, "unpaired UTF-16 surrogate escape \\u%04X in a JSON string", c);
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

static int write_canonical_int(nmms_str_t raw, nmms_buf_t *out, char *err) {
    size_t i = 0;
    bool neg = false;
    if (i < raw.len && raw.data[i] == '-') {
        neg = true;
        i++;
    }
    size_t int_start = i;
    while (i < raw.len && raw.data[i] >= '0' && raw.data[i] <= '9') {
        i++;
    }
    if (i != raw.len) {
        snprintf(err, NMMS_ERR_CAP, "only integer numbers can be hashed canonically");
        return -1;
    }
    size_t dlen = i - int_start;
    bool all_zero = true;
    for (size_t k = 0; k < dlen; k++) {
        if (raw.data[int_start + k] != '0') {
            all_zero = false;
            break;
        }
    }
    if (all_zero) {
        nmms_buf_putc(out, '0');
    } else {
        if (neg) {
            nmms_buf_putc(out, '-');
        }
        nmms_buf_put(out, raw.data + int_start, dlen);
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
            sorted = (nmms_jkv_t *)nmms_arena_alloc(a, j->len * sizeof(nmms_jkv_t));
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
