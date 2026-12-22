/*
 * nmms_json.c — Strict RFC 8259 recursive-descent JSON parser and duplicate-key rejection.
 */

#include "nmms_internal.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    nmms_arena_t *a;
    const char *s;
    size_t len;
    size_t pos;
    char *err;
} jparser_t;

static void jerr(jparser_t *p, const char *msg) {
    if (p->err[0] == '\0') {
        snprintf(p->err, NMMS_ERR_CAP, "bad JSON: offset %zu: %s", p->pos, msg);
    }
}

static void skip_ws(jparser_t *p) {
    while (p->pos < p->len) {
        char c = p->s[p->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') {
            p->pos++;
        } else {
            break;
        }
    }
}

static int hex_digit(unsigned char b) {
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

static size_t encode_utf8(uint32_t cp, char *dst) {
    if (cp <= 0x7fu) {
        dst[0] = (char)cp;
        return 1u;
    }
    if (cp <= 0x7ffu) {
        dst[0] = (char)(0xc0u | (cp >> 6));
        dst[1] = (char)(0x80u | (cp & 0x3fu));
        return 2u;
    }
    if (cp <= 0xffffu) {
        dst[0] = (char)(0xe0u | (cp >> 12));
        dst[1] = (char)(0x80u | ((cp >> 6) & 0x3fu));
        dst[2] = (char)(0x80u | (cp & 0x3fu));
        return 3u;
    }
    dst[0] = (char)(0xf0u | (cp >> 18));
    dst[1] = (char)(0x80u | ((cp >> 12) & 0x3fu));
    dst[2] = (char)(0x80u | ((cp >> 6) & 0x3fu));
    dst[3] = (char)(0x80u | (cp & 0x3fu));
    return 4u;
}

static int parse_hex4(jparser_t *p, uint32_t *out) {
    if (p->pos + 4u > p->len) {
        jerr(p, "illegal \\u escape");
        return -1;
    }
    uint32_t v = 0;
    for (size_t i = 0; i < 4u; i++) {
        int d = hex_digit((unsigned char)p->s[p->pos + i]);
        if (d < 0) {
            jerr(p, "illegal \\u escape");
            return -1;
        }
        v = (v << 4) | (uint32_t)d;
    }
    p->pos += 4u;
    *out = v;
    return 0;
}

static int parse_escape(jparser_t *p, char *dst, size_t *out_len) {
    if (p->pos >= p->len) {
        jerr(p, "unexpected end of string");
        return -1;
    }
    char e = p->s[p->pos++];
    switch (e) {
    case '"':  dst[(*out_len)++] = '"';  return 0;
    case '\\': dst[(*out_len)++] = '\\'; return 0;
    case '/':  dst[(*out_len)++] = '/';  return 0;
    case 'b':  dst[(*out_len)++] = '\b'; return 0;
    case 'f':  dst[(*out_len)++] = '\f'; return 0;
    case 'n':  dst[(*out_len)++] = '\n'; return 0;
    case 'r':  dst[(*out_len)++] = '\r'; return 0;
    case 't':  dst[(*out_len)++] = '\t'; return 0;
    case 'u': {
        uint32_t cp = 0;
        if (parse_hex4(p, &cp) != 0) {
            return -1;
        }
        if (cp >= 0xd800u && cp <= 0xdbffu) {
            if (p->pos + 2u > p->len || p->s[p->pos] != '\\' || p->s[p->pos + 1u] != 'u') {
                jerr(p, "unpaired high surrogate");
                return -1;
            }
            p->pos += 2u;
            uint32_t lo = 0;
            if (parse_hex4(p, &lo) != 0 || lo < 0xdc00u || lo > 0xdfffu) {
                jerr(p, "invalid low surrogate");
                return -1;
            }
            cp = 0x10000u + ((cp - 0xd800u) << 10) + (lo - 0xdc00u);
        } else if (cp >= 0xdc00u && cp <= 0xdfffu) {
            jerr(p, "unpaired low surrogate");
            return -1;
        }
        *out_len += encode_utf8(cp, dst + *out_len);
        return 0;
    }
    default:
        jerr(p, "illegal escape");
        return -1;
    }
}

static int parse_str_raw(jparser_t *p, nmms_str_t *out) {
    if (p->pos >= p->len || p->s[p->pos] != '"') {
        jerr(p, "expected \"");
        return -1;
    }
    p->pos++;
    size_t scan = p->pos;
    while (scan < p->len && p->s[scan] != '"') {
        scan += (p->s[scan] == '\\' && scan + 1u < p->len) ? 2u : 1u;
    }
    if (scan >= p->len) {
        jerr(p, "unterminated string");
        return -1;
    }
    char *dst = (char *)nmms_arena_alloc(p->a, (scan - p->pos) + 1u);
    if (dst == NULL) {
        return -1;
    }
    size_t dlen = 0;
    while (p->pos < p->len && p->s[p->pos] != '"') {
        unsigned char c = (unsigned char)p->s[p->pos];
        if (c < 0x20u) {
            jerr(p, "unexpected character in string");
            return -1;
        }
        if (c == '\\') {
            p->pos++;
            if (parse_escape(p, dst, &dlen) != 0) {
                return -1;
            }
        } else {
            dst[dlen++] = (char)c;
            p->pos++;
        }
    }
    if (p->pos >= p->len || p->s[p->pos] != '"') {
        jerr(p, "unterminated string");
        return -1;
    }
    p->pos++;
    dst[dlen] = '\0';
    out->data = dst;
    out->len = dlen;
    return 0;
}

static int parse_number(jparser_t *p, nmms_json_t *node) {
    size_t start = p->pos;
    if (p->pos < p->len && p->s[p->pos] == '-') {
        p->pos++;
    }
    if (p->pos >= p->len) {
        jerr(p, "expected digit");
        return -1;
    }
    if (p->s[p->pos] == '0') {
        p->pos++;
    } else if (p->s[p->pos] >= '1' && p->s[p->pos] <= '9') {
        while (p->pos < p->len && p->s[p->pos] >= '0' && p->s[p->pos] <= '9') {
            p->pos++;
        }
    } else {
        jerr(p, "expected digit");
        return -1;
    }
    if (p->pos < p->len && p->s[p->pos] == '.') {
        p->pos++;
        if (p->pos >= p->len || p->s[p->pos] < '0' || p->s[p->pos] > '9') {
            jerr(p, "expected digit");
            return -1;
        }
        while (p->pos < p->len && p->s[p->pos] >= '0' && p->s[p->pos] <= '9') {
            p->pos++;
        }
    }
    if (p->pos < p->len && (p->s[p->pos] == 'e' || p->s[p->pos] == 'E')) {
        p->pos++;
        if (p->pos < p->len && (p->s[p->pos] == '+' || p->s[p->pos] == '-')) {
            p->pos++;
        }
        if (p->pos >= p->len || p->s[p->pos] < '0' || p->s[p->pos] > '9') {
            jerr(p, "expected 0-9");
            return -1;
        }
        while (p->pos < p->len && p->s[p->pos] >= '0' && p->s[p->pos] <= '9') {
            p->pos++;
        }
    }
    size_t nlen = p->pos - start;
    char *copy = (char *)nmms_arena_alloc(p->a, nlen + 1u);
    if (copy == NULL) {
        return -1;
    }
    memcpy(copy, p->s + start, nlen);
    copy[nlen] = '\0';
    node->type = NMMS_J_NUM;
    node->sval.data = copy;
    node->sval.len = nlen;
    return 0;
}

static nmms_json_t *parse_value(jparser_t *p);

typedef struct jarr_cell {
    nmms_json_t *val;
    struct jarr_cell *next;
} jarr_cell_t;

static int parse_array(jparser_t *p, nmms_json_t *node) {
    p->pos++;
    skip_ws(p);
    node->type = NMMS_J_ARR;
    if (p->pos < p->len && p->s[p->pos] == ']') {
        p->pos++;
        return 0;
    }
    jarr_cell_t *head = NULL, *tail = NULL;
    size_t count = 0;
    for (;;) {
        nmms_json_t *v = parse_value(p);
        jarr_cell_t *cell = (v != NULL)
            ? (jarr_cell_t *)nmms_arena_alloc(p->a, sizeof(*cell))
            : NULL;
        if (cell == NULL) {
            return -1;
        }
        cell->val = v;
        cell->next = NULL;
        tail = (tail != NULL) ? (tail->next = cell) : (head = cell);
        count++;
        skip_ws(p);
        if (p->pos < p->len && p->s[p->pos] == ',') {
            p->pos++;
            skip_ws(p);
        } else if (p->pos < p->len && p->s[p->pos] == ']') {
            p->pos++;
            break;
        } else {
            jerr(p, "unexpected character in array");
            return -1;
        }
    }
    node->items = (nmms_json_t **)nmms_arena_calloc(p->a, count, sizeof(nmms_json_t *));
    if (node->items == NULL) {
        return -1;
    }
    node->len = count;
    size_t i = 0;
    for (jarr_cell_t *c = head; c != NULL; c = c->next) {
        node->items[i++] = c->val;
    }
    return 0;
}

typedef struct jobj_cell {
    nmms_jkv_t kv;
    struct jobj_cell *next;
} jobj_cell_t;

static jobj_cell_t *parse_kv_cell(jparser_t *p) {
    nmms_str_t key;
    if (parse_str_raw(p, &key) != 0) {
        return NULL;
    }
    skip_ws(p);
    if (p->pos >= p->len || p->s[p->pos] != ':') {
        jerr(p, "expected :");
        return NULL;
    }
    p->pos++;
    nmms_json_t *val = parse_value(p);
    if (val == NULL) {
        return NULL;
    }
    jobj_cell_t *cell = (jobj_cell_t *)nmms_arena_alloc(p->a, sizeof(*cell));
    if (cell == NULL) {
        return NULL;
    }
    cell->kv.key = key;
    cell->kv.val = val;
    cell->next = NULL;
    return cell;
}

static int parse_object(jparser_t *p, nmms_json_t *node) {
    p->pos++;
    skip_ws(p);
    node->type = NMMS_J_OBJ;
    if (p->pos < p->len && p->s[p->pos] == '}') {
        p->pos++;
        return 0;
    }
    jobj_cell_t *head = NULL, *tail = NULL;
    size_t count = 0;
    for (;;) {
        jobj_cell_t *cell = parse_kv_cell(p);
        if (cell == NULL) {
            return -1;
        }
        tail = (tail != NULL) ? (tail->next = cell) : (head = cell);
        count++;
        skip_ws(p);
        if (p->pos < p->len && p->s[p->pos] == ',') {
            p->pos++;
            skip_ws(p);
        } else if (p->pos < p->len && p->s[p->pos] == '}') {
            p->pos++;
            break;
        } else {
            jerr(p, "unexpected character in object");
            return -1;
        }
    }
    node->kvs = (nmms_jkv_t *)nmms_arena_calloc(p->a, count, sizeof(nmms_jkv_t));
    if (node->kvs == NULL) {
        return -1;
    }
    node->len = count;
    size_t i = 0;
    for (jobj_cell_t *c = head; c != NULL; c = c->next) {
        node->kvs[i++] = c->kv;
    }
    return 0;
}

static nmms_json_t *parse_value(jparser_t *p) {
    skip_ws(p);
    if (p->pos >= p->len) {
        jerr(p, "unexpected end of input");
        return NULL;
    }
    nmms_json_t *node = (nmms_json_t *)nmms_arena_alloc(p->a, sizeof(*node));
    if (node == NULL) {
        return NULL;
    }
    memset(node, 0, sizeof(*node));
    char c = p->s[p->pos];
    if (c == '{') {
        return (parse_object(p, node) == 0) ? node : NULL;
    }
    if (c == '[') {
        return (parse_array(p, node) == 0) ? node : NULL;
    }
    if (c == '"') {
        node->type = NMMS_J_STR;
        return (parse_str_raw(p, &node->sval) == 0) ? node : NULL;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
        return (parse_number(p, node) == 0) ? node : NULL;
    }
    if (c == 't' && p->pos + 4u <= p->len && memcmp(p->s + p->pos, "true", 4u) == 0) {
        p->pos += 4u;
        node->type = NMMS_J_BOOL;
        node->bval = true;
        return node;
    }
    if (c == 'f' && p->pos + 5u <= p->len && memcmp(p->s + p->pos, "false", 5u) == 0) {
        p->pos += 5u;
        node->type = NMMS_J_BOOL;
        node->bval = false;
        return node;
    }
    if (c == 'n' && p->pos + 4u <= p->len && memcmp(p->s + p->pos, "null", 4u) == 0) {
        p->pos += 4u;
        node->type = NMMS_J_NULL;
        return node;
    }
    jerr(p, "unexpected input");
    return NULL;
}

static int jstr_cmp(const void *pa, const void *pb) {
    const nmms_str_t *a = (const nmms_str_t *)pa;
    const nmms_str_t *b = (const nmms_str_t *)pb;
    if (a->len != b->len) {
        return (a->len < b->len) ? -1 : 1;
    }
    return (a->len > 0u) ? memcmp(a->data, b->data, a->len) : 0;
}

static int check_obj_dups(nmms_arena_t *a, const nmms_json_t *obj) {
    if (obj->len <= 16u) {
        for (size_t i = 0; i < obj->len; i++) {
            for (size_t j = i + 1u; j < obj->len; j++) {
                if (nmms_str_eq(obj->kvs[i].key, obj->kvs[j].key)) {
                    return -1;
                }
            }
        }
        return 0;
    }
    nmms_arena_mark_t mark = nmms_arena_mark(a);
    nmms_str_t *keys = (nmms_str_t *)nmms_arena_calloc(a, obj->len, sizeof(nmms_str_t));
    if (keys == NULL) {
        nmms_arena_reset(a, mark);
        return NMMS_ERR_OOM;
    }
    for (size_t i = 0; i < obj->len; i++) {
        keys[i] = obj->kvs[i].key;
    }
    qsort(keys, obj->len, sizeof(nmms_str_t), jstr_cmp);
    int rc = 0;
    for (size_t i = 1u; i < obj->len; i++) {
        if (nmms_str_eq(keys[i - 1u], keys[i])) {
            rc = -1;
            break;
        }
    }
    nmms_arena_reset(a, mark);
    return rc;
}

static int check_ast_dups(nmms_arena_t *a, const nmms_json_t *j) {
    if (j->type == NMMS_J_ARR) {
        for (size_t i = 0; i < j->len; i++) {
            int rc = check_ast_dups(a, j->items[i]);
            if (rc != 0) {
                return rc;
            }
        }
    } else if (j->type == NMMS_J_OBJ) {
        int rc = check_obj_dups(a, j);
        if (rc != 0) {
            return rc;
        }
        for (size_t i = 0; i < j->len; i++) {
            rc = check_ast_dups(a, j->kvs[i].val);
            if (rc != 0) {
                return rc;
            }
        }
    }
    return 0;
}

int nmms_json_parse(nmms_arena_t *a, const char *s, size_t len,
                    nmms_json_t **out, char *err) {
    jparser_t p = {a, s, len, 0u, err};
    err[0] = '\0';
    nmms_json_t *root = parse_value(&p);
    if (root == NULL) {
        if (a->oom) {
            snprintf(err, NMMS_ERR_CAP, "out of memory");
        }
        return -1;
    }
    skip_ws(&p);
    if (p.pos != p.len) {
        jerr(&p, "expected end of input");
        return -1;
    }
    int drc = check_ast_dups(a, root);
    if (drc != 0) {
        snprintf(err, NMMS_ERR_CAP,
                 (drc == NMMS_ERR_OOM || a->oom) ? "out of memory"
                                                 : "a JSON object repeats a key");
        return -1;
    }
    *out = root;
    return 0;
}

const nmms_json_t *nmms_json_field(const nmms_json_t *obj, const char *key) {
    if (obj == NULL || obj->type != NMMS_J_OBJ) {
        return NULL;
    }
    size_t klen = strlen(key);
    for (size_t i = 0; i < obj->len; i++) {
        if (obj->kvs[i].key.len == klen
            && (klen == 0u || memcmp(obj->kvs[i].key.data, key, klen) == 0)) {
            return obj->kvs[i].val;
        }
    }
    return NULL;
}
