/*
 * nmms.c — Query dispatcher, JSONL-in-process ABI, and structured C99 API.
 */

#include "nmms_internal.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NMMS_VERSION_STR "0.1.0"

static bool jstr_is(const nmms_json_t *j, const char *lit) {
    size_t n = strlen(lit);
    return j != NULL && j->type == NMMS_J_STR && j->sval.len == n
           && (n == 0u || memcmp(j->sval.data, lit, n) == 0);
}

static void write_line_error(nmms_buf_t *out, const char *msg) {
    nmms_buf_puts(out, "{\"error\":");
    nmms_buf_put_json_str(out, msg, strlen(msg));
    nmms_buf_putc(out, '}');
}

static void write_id_error(nmms_buf_t *out, const nmms_json_t *id, const char *msg) {
    nmms_buf_puts(out, "{\"error\":");
    nmms_buf_put_json_str(out, msg, strlen(msg));
    nmms_buf_puts(out, ",\"id\":");
    nmms_json_write(id, out);
    nmms_buf_putc(out, '}');
}

static void write_degree_reply(nmms_buf_t *out, const nmms_json_t *id,
                               bool has_deg, const nmms_q01_t *deg) {
    nmms_buf_puts(out, "{\"degree\":");
    if (!has_deg) {
        nmms_buf_puts(out, "null");
    } else {
        nmms_buf_putc(out, '"');
        nmms_q01_format(deg, out);
        nmms_buf_putc(out, '"');
    }
    nmms_buf_puts(out, ",\"id\":");
    nmms_json_write(id, out);
    nmms_buf_putc(out, '}');
}

static void write_eval_reply(nmms_buf_t *out, const nmms_json_t *id, const nmms_eval_out_t *ev,
                             int cert_tri, const nmms_q01_t *thresh) {
    nmms_buf_puts(out, "{\"cert_ok\":");
    nmms_buf_puts(out, cert_tri < 0 ? "null" : (cert_tri ? "true" : "false"));
    nmms_buf_puts(out, ",\"derivable\":");
    nmms_buf_puts(out, ev->derivable ? "true" : "false");
    nmms_buf_puts(out, ",\"id\":");
    nmms_json_write(id, out);
    nmms_buf_puts(out, ",\"refute_len\":");
    if (ev->derivable) {
        nmms_buf_puts(out, "null");
    } else {
        nmms_buf_put_u64(out, (uint64_t)ev->refute_len);
    }
    nmms_buf_puts(out, ",\"refute_ok\":");
    if (ev->derivable) {
        nmms_buf_puts(out, "null");
    } else {
        nmms_buf_puts(out, ev->refute_ok ? "true" : "false");
    }
    if (thresh != NULL) {
        nmms_buf_puts(out, ",\"threshold\":\"");
        nmms_q01_format(thresh, out);
        nmms_buf_putc(out, '"');
    }
    nmms_buf_putc(out, '}');
}

static int parse_formula_list(nmms_arena_t *a, const nmms_json_t *obj, const char *key,
                              const nmms_formula_t ***out, size_t *out_len, char *err) {
    const nmms_json_t *arr = nmms_json_field(obj, key);
    if (arr == NULL) {
        snprintf(err, NMMS_ERR_CAP, "property not found: %s", key);
        return -1;
    }
    if (arr->type != NMMS_J_ARR) {
        snprintf(err, NMMS_ERR_CAP, "array expected");
        return -1;
    }
    const nmms_formula_t **fs = NULL;
    if (arr->len > 0u) {
        fs = (const nmms_formula_t **)nmms_arena_calloc(
            a, arr->len, sizeof(const nmms_formula_t *));
        if (fs == NULL) {
            snprintf(err, NMMS_ERR_CAP, "out of memory");
            return -1;
        }
        for (size_t i = 0; i < arr->len; i++) {
            if (nmms_parse_formula(a, arr->items[i], &fs[i], err) != 0) {
                return -1;
            }
        }
    }
    *out = fs;
    *out_len = arr->len;
    return 0;
}

typedef struct {
    bool has_thresh;
    nmms_q01_t thresh;
    bool ask_degree;
} weight_opts_t;

static int parse_weight_opts(const nmms_json_t *root, const nmms_parsed_base_t *pb,
                             weight_opts_t *opts, char *err) {
    memset(opts, 0, sizeof(*opts));
    const nmms_json_t *tj = nmms_json_field(root, "threshold");
    if (tj != NULL && tj->type != NMMS_J_NULL) {
        if (tj->type != NMMS_J_STR) {
            snprintf(err, NMMS_ERR_CAP, "a weight must be a string \"n/d\" of digits");
            return -1;
        }
        if (nmms_q01_parse(tj->sval.data, tj->sval.len, &opts->thresh, err, NMMS_ERR_CAP) != 0) {
            return -1;
        }
        opts->has_thresh = true;
    }
    const nmms_json_t *dj = nmms_json_field(root, "degree");
    if (dj != NULL && dj->type != NMMS_J_NULL) {
        if (dj->type != NMMS_J_BOOL) {
            snprintf(err, NMMS_ERR_CAP, "\"degree\" must be true or false");
            return -1;
        }
        opts->ask_degree = dj->bval;
    }
    if (opts->has_thresh && opts->ask_degree) {
        snprintf(err, NMMS_ERR_CAP, "give \"threshold\" or \"degree\": true, not both");
        return -1;
    }
    if (opts->has_thresh || opts->ask_degree) {
        for (size_t i = 0; i < pb->len; i++) {
            if (!pb->has_weight[i]) {
                snprintf(err, NMMS_ERR_CAP,
                         "a weighted query needs a \"weight\" on every entry of the base");
                return -1;
            }
        }
    } else {
        for (size_t i = 0; i < pb->len; i++) {
            if (pb->has_weight[i]) {
                snprintf(err, NMMS_ERR_CAP,
                         "entry weights given, but the query has neither \"threshold\" "
                         "nor \"degree\": true");
                return -1;
            }
        }
    }
    return 0;
}

static int select_active_base(nmms_arena_t *a, const nmms_parsed_base_t *pb,
                              const weight_opts_t *opts, nmms_base_t *out, char *err) {
    if (!opts->has_thresh) {
        out->entries = pb->entries;
        out->len = pb->len;
        return 0;
    }
    nmms_entry_t *cut = NULL;
    size_t clen = 0;
    if (pb->len > 0u) {
        cut = (nmms_entry_t *)nmms_arena_calloc(a, pb->len, sizeof(nmms_entry_t));
        if (cut == NULL) {
            snprintf(err, NMMS_ERR_CAP, "out of memory");
            return -1;
        }
        for (size_t i = 0; i < pb->len; i++) {
            if (nmms_q01_le(&opts->thresh, &pb->weights[i])) {
                cut[clen++] = pb->entries[i];
            }
        }
    }
    out->entries = cut;
    out->len = clen;
    return 0;
}

static int set_search_err(int rc, char *err) {
    if (err[0] == '\0') {
        snprintf(err, NMMS_ERR_CAP,
                 rc == NMMS_ERR_LIMIT ? "proof search work limit exceeded" : "out of memory");
    }
    return -1;
}

static int eval_cert_opt(nmms_arena_t *a, const nmms_json_t *root, const nmms_parsed_base_t *pb,
                         const nmms_compiled_base_t *cb, const nmms_sequent_t *seq, char *err) {
    const nmms_json_t *cj = nmms_json_field(root, "cert");
    if (cj == NULL || cj->type == NMMS_J_NULL) {
        return -1;
    }
    const nmms_cert_t *cert = NULL;
    if (nmms_parse_cert(a, cj, &cert, err) != 0 || nmms_check_lang_cert(pb, cert, err) != 0) {
        return -2;
    }
    int crc = nmms_check_cert(a, cb, cert, seq);
    if (crc < 0 || a->oom || a->limit_hit) {
        set_search_err((crc == NMMS_ERR_LIMIT || a->limit_hit) ? NMMS_ERR_LIMIT : NMMS_ERR_OOM,
                       err);
        return -2;
    }
    return crc;
}

static int eval_sequent_query(nmms_arena_t *a, const nmms_json_t *root, const nmms_json_t *id,
                              nmms_buf_t *out, char *err) {
    const nmms_json_t *bj = nmms_json_field(root, "base");
    if (bj == NULL) {
        snprintf(err, NMMS_ERR_CAP, "property not found: base");
        return -1;
    }
    nmms_parsed_base_t pb;
    const nmms_formula_t **ant = NULL, **con = NULL;
    size_t ant_len = 0, con_len = 0;
    if (nmms_parse_base(a, bj, &pb, err) != 0
        || parse_formula_list(a, root, "antecedent", &ant, &ant_len, err) != 0
        || parse_formula_list(a, root, "consequent", &con, &con_len, err) != 0
        || nmms_check_lang_formulas(&pb, "the sequent", ant, ant_len, err) != 0
        || nmms_check_lang_formulas(&pb, "the sequent", con, con_len, err) != 0) {
        return -1;
    }
    weight_opts_t wopts;
    if (parse_weight_opts(root, &pb, &wopts, err) != 0) {
        return -1;
    }
    nmms_sequent_t seq = {ant, ant_len, con, con_len};
    if (wopts.ask_degree) {
        nmms_base_t raw = {pb.entries, pb.len};
        nmms_q01_t deg;
        int drc = nmms_compute_degree(a, &raw, pb.weights, &seq, &deg);
        if (drc < 0) {
            return set_search_err(drc, err);
        }
        write_degree_reply(out, id, drc == 1, &deg);
        return 0;
    }
    const nmms_json_t *ej = nmms_json_field(root, "engine");
    if (ej != NULL && ej->type != NMMS_J_NULL && !jstr_is(ej, "fast")
        && !jstr_is(ej, "backtracking")) {
        snprintf(err, NMMS_ERR_CAP, "unknown engine (expected \"fast\" or \"backtracking\")");
        return -1;
    }
    nmms_base_t active;
    nmms_compiled_base_t cb;
    nmms_eval_out_t ev;
    if (select_active_base(a, &pb, &wopts, &active, err) != 0) {
        return set_search_err(NMMS_ERR_OOM, err);
    }
    int brc = nmms_compile_base(a, &active, &cb);
    if (brc != 0) {
        return set_search_err(brc, err);
    }
    int prc = nmms_prove_and_refute(a, &cb, &seq, &ev);
    if (prc != 0) {
        return set_search_err(prc, err);
    }
    int cert_tri = eval_cert_opt(a, root, &pb, &cb, &seq, err);
    if (cert_tri == -2) {
        return -1;
    }
    write_eval_reply(out, id, &ev, cert_tri, wopts.has_thresh ? &wopts.thresh : NULL);
    return 0;
}

static bool is_ascii_ws(char c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r';
}

static void dispatch_parsed_root(nmms_arena_t *arena, const nmms_json_t *root, nmms_buf_t *out) {
    nmms_json_t null_id;
    memset(&null_id, 0, sizeof(null_id));
    const nmms_json_t *id = nmms_json_field(root, "id");
    if (id == NULL) {
        id = &null_id;
    }
    if (root->type != NMMS_J_OBJ) {
        write_id_error(out, id, "object expected");
        return;
    }
    char err[NMMS_ERR_CAP];
    err[0] = '\0';
    const nmms_json_t *op = nmms_json_field(root, "op");
    int rc = 0;
    if (op != NULL) {
        if (jstr_is(op, "closure")) {
            rc = nmms_handle_closure(arena, root, id, out, err);
        } else {
            snprintf(err, sizeof(err), "unknown op");
            rc = -1;
        }
    } else {
        rc = eval_sequent_query(arena, root, id, out, err);
    }
    if (rc != 0) {
        nmms_utf8_trunc(err);
        write_id_error(out, id, err[0] != '\0' ? err : "evaluation error");
    }
}

static int eval_line_into(const char *s, size_t len, bool skip_blank, nmms_buf_t *out) {
    if (len > NMMS_MAX_LINE_BYTES) {
        char msg[NMMS_ERR_CAP];
        snprintf(msg, sizeof(msg), "line longer than --max-line-bytes %u",
                 (unsigned)NMMS_MAX_LINE_BYTES);
        write_line_error(out, msg);
        return 1;
    }
    if (!nmms_valid_utf8(s, len)) {
        write_line_error(out, "line is not valid UTF-8");
        return 1;
    }
    size_t start = 0;
    while (start < len && is_ascii_ws(s[start])) {
        start++;
    }
    size_t end = len;
    while (end > start && is_ascii_ws(s[end - 1u])) {
        end--;
    }
    if (start == end) {
        if (skip_blank) {
            return 0;
        }
        write_line_error(out, "bad JSON: empty input");
        return 1;
    }
    char err[NMMS_ERR_CAP];
    err[0] = '\0';
    if (nmms_prescan(s + start, end - start, NMMS_MAX_DEPTH, err, sizeof(err)) != 0) {
        nmms_utf8_trunc(err);
        write_line_error(out, err);
        return 1;
    }
    nmms_arena_t arena;
    nmms_arena_init(&arena);
    nmms_json_t *root = NULL;
    if (nmms_json_parse(&arena, s + start, end - start, &root, err) != 0) {
        nmms_utf8_trunc(err);
        write_line_error(out, err);
    } else {
        dispatch_parsed_root(&arena, root, out);
    }
    nmms_arena_destroy(&arena);
    return 1;
}

/* --------------------------------------------------------------------------
 * Public JSONL-in-process C ABI
 * -------------------------------------------------------------------------- */

char *nmms_eval_json(const char *query_json, size_t len) {
    nmms_buf_t out;
    nmms_buf_init(&out);
    const char *src = (query_json != NULL) ? query_json : "";
    size_t slen = (query_json != NULL) ? len : 0u;
    eval_line_into(src, slen, false, &out);
    if (out.oom) {
        nmms_buf_free(&out);
        return NULL;
    }
    return out.data;
}

char *nmms_eval_batch_jsonl(const char *jsonl, size_t len) {
    nmms_buf_t out;
    nmms_buf_init(&out);
    nmms_buf_put(&out, "", 0u);
    if (jsonl == NULL || len == 0u) {
        return out.oom ? (nmms_buf_free(&out), (char *)NULL) : out.data;
    }
    size_t pos = 0;
    while (pos < len) {
        size_t nl = pos;
        while (nl < len && jsonl[nl] != '\n') {
            nl++;
        }
        int emitted = eval_line_into(jsonl + pos, nl - pos, true, &out);
        if (emitted) {
            nmms_buf_putc(&out, '\n');
        }
        if (out.oom) {
            nmms_buf_free(&out);
            return NULL;
        }
        pos = (nl < len) ? (nl + 1u) : len;
    }
    return out.data;
}

void nmms_free(char *ptr) {
    free(ptr);
}

const char *nmms_version(void) {
    return NMMS_VERSION_STR;
}

/* --------------------------------------------------------------------------
 * Public Structured C99 API
 * -------------------------------------------------------------------------- */

int nmms_decide(const nmms_base_t *base, const nmms_sequent_t *seq, nmms_eval_out_t *out) {
    if (out == NULL || nmms_validate_base(base) != 0 || nmms_validate_sequent(seq) != 0) {
        return NMMS_ERR_INVALID;
    }
    nmms_arena_t arena;
    nmms_arena_init(&arena);
    nmms_compiled_base_t cb;
    int rc = nmms_compile_base(&arena, base, &cb);
    if (rc == 0) {
        rc = nmms_prove_and_refute(&arena, &cb, seq, out);
    }
    nmms_arena_destroy(&arena);
    return rc;
}

int nmms_decide_weighted_degree(const nmms_base_t *base, const char *const *weights,
                                const nmms_sequent_t *seq, char *degree_buf, size_t buf_cap) {
    if (degree_buf == NULL || buf_cap == 0u || nmms_validate_base(base) != 0
        || nmms_validate_sequent(seq) != 0 || (base->len > 0u && weights == NULL)) {
        return NMMS_ERR_INVALID;
    }
    nmms_arena_t arena;
    nmms_arena_init(&arena);
    nmms_q01_t *ws = NULL;
    char err[NMMS_ERR_CAP];
    if (base->len > 0u) {
        ws = (nmms_q01_t *)nmms_arena_calloc(&arena, base->len, sizeof(nmms_q01_t));
        if (ws == NULL) {
            nmms_arena_destroy(&arena);
            return NMMS_ERR_OOM;
        }
        for (size_t i = 0; i < base->len; i++) {
            if (weights[i] == NULL
                || nmms_q01_parse(weights[i], strlen(weights[i]), &ws[i], err, sizeof(err)) != 0) {
                nmms_arena_destroy(&arena);
                return NMMS_ERR_INVALID;
            }
        }
    }
    nmms_q01_t deg;
    int rc = nmms_compute_degree(&arena, base, ws, seq, &deg);
    nmms_arena_destroy(&arena);
    if (rc <= 0) {
        return rc;
    }
    nmms_buf_t tmp;
    nmms_buf_init(&tmp);
    nmms_q01_format(&deg, &tmp);
    if (tmp.oom) {
        nmms_buf_free(&tmp);
        return NMMS_ERR_OOM;
    }
    if (tmp.len + 1u > buf_cap) {
        nmms_buf_free(&tmp);
        return NMMS_ERR_INVALID;
    }
    memcpy(degree_buf, tmp.data, tmp.len + 1u);
    nmms_buf_free(&tmp);
    return 1;
}
