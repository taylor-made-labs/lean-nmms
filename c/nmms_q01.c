/*
 * nmms_q01.c — Arena allocator, dynamic byte buffer, and exact 40-digit Q01 rationals.
 */

#include "nmms_internal.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NMMS_SLAB_MIN 8192u
#define NMMS_SLAB_MAX (1u << 20)
#define NMMS_BASE_1E9 1000000000ULL

/* --------------------------------------------------------------------------
 * Slab bump arena
 * -------------------------------------------------------------------------- */

void nmms_arena_init(nmms_arena_t *a) {
    a->head = NULL;
    a->total_bytes = 0u;
    a->work_rem = NMMS_MAX_WORK_UNITS;
    a->steps_rem = NMMS_MAX_PROOF_STEPS;
    a->oom = 0;
    a->limit_hit = 0;
}

void nmms_arena_destroy(nmms_arena_t *a) {
    nmms_slab_t *cur = a->head;
    while (cur != NULL) {
        nmms_slab_t *next = cur->next;
        free(cur);
        cur = next;
    }
    a->head = NULL;
    a->total_bytes = 0u;
}

static size_t next_slab_cap(const nmms_slab_t *s, size_t aligned) {
    size_t cap = NMMS_SLAB_MIN;
    if (s != NULL) {
        cap = (s->cap < NMMS_SLAB_MAX) ? (s->cap * 2u) : NMMS_SLAB_MAX;
        if (cap > NMMS_SLAB_MAX) {
            cap = NMMS_SLAB_MAX;
        }
    }
    return (cap < aligned) ? aligned : cap;
}

void *nmms_arena_alloc(nmms_arena_t *a, size_t size) {
    if (a->oom) {
        return NULL;
    }
    size_t aligned = (size == 0u) ? 8u : ((size + 7u) & ~(size_t)7u);
    if (aligned < size) {
        a->oom = 1;
        return NULL;
    }
    nmms_slab_t *s = a->head;
    if (s == NULL || aligned > s->cap - s->used) {
        if (a->total_bytes >= NMMS_MAX_ARENA_BYTES) {
            a->oom = 1;
            return NULL;
        }
        size_t rem = NMMS_MAX_ARENA_BYTES - a->total_bytes;
        if (rem < sizeof(nmms_slab_t) || aligned > rem - sizeof(nmms_slab_t)) {
            a->oom = 1;
            return NULL;
        }
        size_t next_cap = next_slab_cap(s, aligned);
        if (next_cap > rem - sizeof(nmms_slab_t)) {
            next_cap = rem - sizeof(nmms_slab_t);
        }
        size_t slab_bytes = sizeof(nmms_slab_t) + next_cap;
        nmms_slab_t *ns = (nmms_slab_t *)malloc(slab_bytes);
        if (ns == NULL) {
            a->oom = 1;
            return NULL;
        }
        ns->next = s;
        ns->cap = next_cap;
        ns->used = 0;
        a->head = ns;
        a->total_bytes += slab_bytes;
        s = ns;
    }
    unsigned char *base = (unsigned char *)(s + 1);
    void *ptr = base + s->used;
    s->used += aligned;
    return ptr;
}

void *nmms_arena_calloc(nmms_arena_t *a, size_t count, size_t elem_size) {
    if (a->oom) {
        return NULL;
    }
    if (elem_size != 0u && count > SIZE_MAX / elem_size) {
        a->oom = 1;
        return NULL;
    }
    size_t total = count * elem_size;
    void *ptr = nmms_arena_alloc(a, total);
    if (ptr != NULL && total > 0u) {
        memset(ptr, 0, total);
    }
    return ptr;
}

nmms_arena_mark_t nmms_arena_mark(const nmms_arena_t *a) {
    nmms_arena_mark_t m;
    m.slab = a->head;
    m.used = (a->head != NULL) ? a->head->used : 0;
    return m;
}

void nmms_arena_reset(nmms_arena_t *a, nmms_arena_mark_t mark) {
    while (a->head != NULL && a->head != mark.slab) {
        nmms_slab_t *next = a->head->next;
        size_t slab_bytes = sizeof(nmms_slab_t) + a->head->cap;
        a->total_bytes = (a->total_bytes >= slab_bytes) ? (a->total_bytes - slab_bytes) : 0u;
        free(a->head);
        a->head = next;
    }
    if (a->head != NULL) {
        a->head->used = mark.used;
    }
}

bool nmms_arena_charge(nmms_arena_t *a, uint64_t cost) {
    if (a->limit_hit) {
        return false;
    }
    if (cost > a->work_rem) {
        a->work_rem = 0u;
        a->limit_hit = 1;
        return false;
    }
    a->work_rem -= cost;
    return true;
}

bool nmms_arena_step(nmms_arena_t *a) {
    if (a->limit_hit) {
        return false;
    }
    if (a->steps_rem == 0u) {
        a->limit_hit = 1;
        return false;
    }
    a->steps_rem--;
    return true;
}

uint64_t nmms_fnv1a(nmms_str_t s) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < s.len; i++) {
        h ^= (uint64_t)(unsigned char)s.data[i];
        h *= 1099511628211ULL;
    }
    return h;
}

/* --------------------------------------------------------------------------
 * Dynamic output buffer
 * -------------------------------------------------------------------------- */

void nmms_buf_init(nmms_buf_t *b) {
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
    b->oom = 0;
}

void nmms_buf_free(nmms_buf_t *b) {
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static int buf_reserve(nmms_buf_t *b, size_t extra) {
    if (b->oom) {
        return 0;
    }
    if (extra > SIZE_MAX - b->len - 1u) {
        b->oom = 1;
        return 0;
    }
    size_t need = b->len + extra + 1u;
    if (need <= b->cap) {
        return 1;
    }
    size_t ncap = (b->cap == 0) ? 256u : b->cap;
    while (ncap < need) {
        if (ncap > SIZE_MAX / 2u) {
            ncap = need;
            break;
        }
        ncap *= 2u;
    }
    char *nd = (char *)realloc(b->data, ncap);
    if (nd == NULL) {
        b->oom = 1;
        return 0;
    }
    b->data = nd;
    b->cap = ncap;
    return 1;
}

void nmms_buf_put(nmms_buf_t *b, const char *s, size_t n) {
    if (n == 0) {
        if (b->data == NULL && buf_reserve(b, 0)) {
            b->data[0] = '\0';
        }
        return;
    }
    if (!buf_reserve(b, n)) {
        return;
    }
    memcpy(b->data + b->len, s, n);
    b->len += n;
    b->data[b->len] = '\0';
}

void nmms_buf_puts(nmms_buf_t *b, const char *s) {
    nmms_buf_put(b, s, strlen(s));
}

void nmms_buf_putc(nmms_buf_t *b, char c) {
    if (!buf_reserve(b, 1u)) {
        return;
    }
    b->data[b->len++] = c;
    b->data[b->len] = '\0';
}

void nmms_buf_put_u64(nmms_buf_t *b, uint64_t v) {
    char tmp[32];
    int n = snprintf(tmp, sizeof(tmp), "%llu", (unsigned long long)v);
    if (n > 0) {
        nmms_buf_put(b, tmp, (size_t)n);
    }
}

void nmms_buf_put_json_str(nmms_buf_t *b, const char *s, size_t n) {
    static const char hex[] = "0123456789abcdef";
    nmms_buf_putc(b, '"');
    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '"') {
            nmms_buf_put(b, "\\\"", 2u);
        } else if (c == '\\') {
            nmms_buf_put(b, "\\\\", 2u);
        } else if (c == '\b') {
            nmms_buf_put(b, "\\b", 2u);
        } else if (c == '\f') {
            nmms_buf_put(b, "\\f", 2u);
        } else if (c == '\n') {
            nmms_buf_put(b, "\\n", 2u);
        } else if (c == '\r') {
            nmms_buf_put(b, "\\r", 2u);
        } else if (c == '\t') {
            nmms_buf_put(b, "\\t", 2u);
        } else if (c < 0x20u) {
            char esc[6] = {'\\', 'u', '0', '0', hex[c >> 4], hex[c & 0x0fu]};
            nmms_buf_put(b, esc, 6u);
        } else {
            nmms_buf_putc(b, (char)c);
        }
    }
    nmms_buf_putc(b, '"');
}

/* --------------------------------------------------------------------------
 * Exact 40-digit rational Q01 in [0, 1]
 * -------------------------------------------------------------------------- */

static int parse_u135(const char *s, size_t len, nmms_u135_t *out) {
    if (len == 0 || len > 40u) {
        return -1;
    }
    memset(out, 0, sizeof(*out));
    for (size_t i = 0; i < len; i++) {
        if (s[i] < '0' || s[i] > '9') {
            return -1;
        }
    }
    size_t limb = 0;
    size_t end = len;
    while (end > 0) {
        size_t start = (end > 9u) ? (end - 9u) : 0u;
        uint32_t v = 0;
        for (size_t i = start; i < end; i++) {
            v = v * 10u + (uint32_t)(s[i] - '0');
        }
        out->d[limb++] = v;
        end = start;
    }
    return 0;
}

static bool u135_is_zero(const nmms_u135_t *x) {
    return (x->d[0] | x->d[1] | x->d[2] | x->d[3] | x->d[4]) == 0u;
}

static bool u135_le(const nmms_u135_t *a, const nmms_u135_t *b) {
    for (int i = 4; i >= 0; i--) {
        if (a->d[i] != b->d[i]) {
            return a->d[i] < b->d[i];
        }
    }
    return true;
}

static void u135_mul(const nmms_u135_t *a, const nmms_u135_t *b, uint32_t prod[10]) {
    memset(prod, 0, 10u * sizeof(uint32_t));
    for (size_t i = 0; i < 5u; i++) {
        uint64_t carry = 0;
        for (size_t j = 0; j < 5u; j++) {
            uint64_t acc = (uint64_t)prod[i + j]
                + (uint64_t)a->d[i] * (uint64_t)b->d[j] + carry;
            prod[i + j] = (uint32_t)(acc % NMMS_BASE_1E9);
            carry = acc / NMMS_BASE_1E9;
        }
        prod[i + 5u] = (uint32_t)carry;
    }
}

static void u135_format(const nmms_u135_t *x, nmms_buf_t *out) {
    int top = 4;
    while (top > 0 && x->d[top] == 0u) {
        top--;
    }
    nmms_buf_put_u64(out, (uint64_t)x->d[top]);
    for (int i = top - 1; i >= 0; i--) {
        char chunk[16];
        snprintf(chunk, sizeof(chunk), "%09" PRIu32, x->d[i]);
        nmms_buf_put(out, chunk, 9u);
    }
}

nmms_q01_t nmms_q01_zero(void) {
    nmms_q01_t z;
    memset(&z, 0, sizeof(z));
    z.den.d[0] = 1u;
    return z;
}

int nmms_q01_parse(const char *s, size_t len, nmms_q01_t *out, char *err, size_t err_cap) {
    size_t slash = len;
    for (size_t i = 0; i < len; i++) {
        if (s[i] == '/') {
            if (slash != len) {
                snprintf(err, err_cap, "bad weight: expected \"n/d\"");
                return -1;
            }
            slash = i;
        }
    }
    nmms_u135_t n;
    nmms_u135_t d;
    memset(&d, 0, sizeof(d));
    if (slash == len) {
        if (parse_u135(s, len, &n) != 0) {
            snprintf(err, err_cap, "bad weight: expected \"n/d\" with at most 40 digits each");
            return -1;
        }
        d.d[0] = 1u;
    } else {
        if (parse_u135(s, slash, &n) != 0
            || parse_u135(s + slash + 1u, len - slash - 1u, &d) != 0) {
            snprintf(err, err_cap, "bad weight: expected \"n/d\" with at most 40 digits each");
            return -1;
        }
    }
    if (u135_is_zero(&d)) {
        snprintf(err, err_cap, "weight has denominator 0");
        return -1;
    }
    if (!u135_le(&n, &d)) {
        snprintf(err, err_cap, "weight is above 1");
        return -1;
    }
    out->num = n;
    out->den = d;
    return 0;
}

bool nmms_q01_le(const nmms_q01_t *a, const nmms_q01_t *b) {
    uint32_t lhs[10];
    uint32_t rhs[10];
    u135_mul(&a->num, &b->den, lhs);
    u135_mul(&b->num, &a->den, rhs);
    for (int i = 9; i >= 0; i--) {
        if (lhs[i] != rhs[i]) {
            return lhs[i] < rhs[i];
        }
    }
    return true;
}

void nmms_q01_format(const nmms_q01_t *q, nmms_buf_t *out) {
    u135_format(&q->num, out);
    nmms_buf_putc(out, '/');
    u135_format(&q->den, out);
}
