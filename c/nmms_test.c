/*
 * nmms_test.c — Native C99 unit & hardening regression tests for libnmms.
 */

#include "nmms_internal.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond)                                                               \
    do {                                                                          \
        if (!(cond)) {                                                            \
            fprintf(stderr, "CHECK FAILED at %s:%d: %s\n", __FILE__, __LINE__,    \
                    #cond);                                                       \
            abort();                                                              \
        }                                                                         \
    } while (0)

static void expect_contains(const char *query, const char *needle) {
    char *res = nmms_eval_json(query, strlen(query));
    CHECK(res != NULL);
    if (strstr(res, needle) == NULL) {
        fprintf(stderr, "FAIL:\n  query:  %s\n  expect: %s\n  got:    %s\n", query, needle, res);
        nmms_free(res);
        abort();
    }
    nmms_free(res);
}

static void test_json_abi(void) {
    CHECK(nmms_version() != NULL && strlen(nmms_version()) > 0u);

    expect_contains(
        "{\"id\":1,\"base\":{\"language\":[\"p\"],\"consequences\":[]},"
        "\"antecedent\":[{\"atom\":\"p\"}],\"consequent\":[{\"atom\":\"p\"}]}",
        "\"derivable\":false");

    expect_contains(
        "{\"id\":2,\"base\":{\"language\":[\"p\",\"q\",\"r\",\"s\"],"
        "\"consequences\":[{\"antecedent\":[\"p\"],\"consequent\":[\"q\"],"
        "\"robustness\":{\"kind\":\"guarded\",\"unless\":{\"antecedent\":[\"r\"],"
        "\"pairs\":[{\"antecedent\":[\"s\"],\"consequent\":[\"q\"]}]}}}]},"
        "\"antecedent\":[{\"atom\":\"p\"}],\"consequent\":[{\"atom\":\"q\"}]}",
        "\"derivable\":true");
    expect_contains(
        "{\"id\":3,\"base\":{\"language\":[\"p\",\"q\",\"r\",\"s\"],"
        "\"consequences\":[{\"antecedent\":[\"p\"],\"consequent\":[\"q\"],"
        "\"robustness\":{\"kind\":\"guarded\",\"unless\":{\"antecedent\":[\"r\"],"
        "\"pairs\":[{\"antecedent\":[\"s\"],\"consequent\":[\"q\"]}]}}}]},"
        "\"antecedent\":[{\"atom\":\"p\"},{\"atom\":\"s\"}],\"consequent\":[{\"atom\":\"q\"}]}",
        "\"derivable\":false");

    expect_contains(
        "{\"id\":1,\"base\":{\"consequences\":[]},\"antecedent\":[{\"atom\":\"r\","
        "\"\\u0061tom\":\"p\"}],\"consequent\":[]}",
        "repeats a key");
    expect_contains(
        "{\"id\":1,\"base\":{\"consequences\":[]},\"antecedent\":[{\"atom\":\"\\uDC80\"}],"
        "\"consequent\":[]}",
        "unpaired UTF-16 surrogate escape");

    expect_contains(
        "{\"id\":4,\"base\":{\"language\":[\"p\",\"q\",\"r\"],"
        "\"consequences\":["
        "{\"antecedent\":[\"p\"],\"consequent\":[\"q\"],\"weight\":\"9999999999999999999999999999999999999998/9999999999999999999999999999999999999999\"},"
        "{\"antecedent\":[\"p\"],\"consequent\":[\"r\"],\"weight\":\"1/2\"},"
        "{\"antecedent\":[\"p\"],\"consequent\":[\"q\",\"r\"],\"weight\":\"1/2\"}]},"
        "\"antecedent\":[{\"atom\":\"p\"}],\"consequent\":[{\"conj\":[{\"atom\":\"q\"},{\"atom\":\"r\"}]}],"
        "\"degree\":true}",
        "\"degree\":\"1/2\"");

    const char *batch =
        "\n"
        "{\"id\":10,\"base\":{\"consequences\":[{\"antecedent\":[\"p\"],\"consequent\":[\"q\"]}]},"
        "\"antecedent\":[{\"atom\":\"p\"}],\"consequent\":[{\"atom\":\"q\"}]}\n"
        "   \r\n"
        "{\"id\":11,\"base\":{\"consequences\":[]},\"antecedent\":[],\"consequent\":[]}\n";
    char *bout = nmms_eval_batch_jsonl(batch, strlen(batch));
    CHECK(bout != NULL);
    CHECK(strstr(bout, "\"id\":10") != NULL && strstr(bout, "\"derivable\":true") != NULL);
    CHECK(strstr(bout, "\"id\":11") != NULL && strstr(bout, "\"derivable\":false") != NULL);
    nmms_free(bout);
}

static void test_structured_api(void) {
    nmms_str_t p = {"p", 1u}, q = {"q", 1u}, r = {"r", 1u};
    nmms_formula_t fp = {NMMS_ATOM, p, NULL, NULL};
    nmms_formula_t fq = {NMMS_ATOM, q, NULL, NULL};
    nmms_formula_t fr = {NMMS_ATOM, r, NULL, NULL};
    nmms_formula_t f_qr = {NMMS_CONJ, {NULL, 0u}, &fq, &fr};

    nmms_str_t ant1[1] = {p}, con1[1] = {q};
    nmms_str_t ant2[1] = {p}, con2[1] = {r};
    nmms_str_t ant3[1] = {p}, con3[2] = {q, r};
    nmms_entry_t entries[3] = {
        {ant1, 1u, con1, 1u, NMMS_ROB_EXACT, {NULL, 0u, NULL, 0u, NULL, 0u}},
        {ant2, 1u, con2, 1u, NMMS_ROB_EXACT, {NULL, 0u, NULL, 0u, NULL, 0u}},
        {ant3, 1u, con3, 2u, NMMS_ROB_EXACT, {NULL, 0u, NULL, 0u, NULL, 0u}}
    };
    nmms_base_t base = {entries, 3u};

    const nmms_formula_t *seq_ant[1] = {&fp};
    const nmms_formula_t *seq_con[1] = {&f_qr};
    nmms_sequent_t seq = {seq_ant, 1u, seq_con, 1u};

    nmms_eval_out_t out;
    CHECK(nmms_decide(&base, &seq, &out) == 0);
    CHECK(out.derivable == true);

    const char *weights[3] = {"1", "1/2", "1/2"};
    char deg_buf[96];
    int drc = nmms_decide_weighted_degree(&base, weights, &seq, deg_buf, sizeof(deg_buf));
    CHECK(drc == 1 && strcmp(deg_buf, "1/2") == 0);

    const nmms_formula_t *bad_ant[1] = {&fq};
    const nmms_formula_t *bad_con[1] = {&fp};
    nmms_sequent_t bad_seq = {bad_ant, 1u, bad_con, 1u};
    CHECK(nmms_decide(&base, &bad_seq, &out) == 0);
    CHECK(out.derivable == false && out.refute_ok == true && out.refute_len == 0u);
    CHECK(nmms_decide_weighted_degree(&base, weights, &bad_seq, deg_buf, sizeof(deg_buf)) == 0);

    /* Distinct NMMS_ERR_INVALID for null/zero/too-small buffer. */
    CHECK(nmms_decide_weighted_degree(&base, weights, &seq, NULL, 96u) == NMMS_ERR_INVALID);
    CHECK(nmms_decide_weighted_degree(&base, weights, &seq, deg_buf, 0u) == NMMS_ERR_INVALID);
    CHECK(nmms_decide_weighted_degree(&base, weights, &bad_seq, NULL, 0u) == NMMS_ERR_INVALID);
    CHECK(nmms_decide_weighted_degree(&base, weights, &seq, deg_buf, 2u) == NMMS_ERR_INVALID);
}

static void test_structured_invalid_pointers(void) {
    nmms_base_t empty_b = {NULL, 0u};
    nmms_sequent_t empty_s = {NULL, 0u, NULL, 0u};
    nmms_eval_out_t out;

    nmms_base_t null_entries = {NULL, 1u};
    CHECK(nmms_decide(&null_entries, &empty_s, &out) == NMMS_ERR_INVALID);
    nmms_sequent_t null_ant = {NULL, 1u, NULL, 0u};
    nmms_sequent_t null_con = {NULL, 0u, NULL, 1u};
    CHECK(nmms_decide(&empty_b, &null_ant, &out) == NMMS_ERR_INVALID);
    CHECK(nmms_decide(&empty_b, &null_con, &out) == NMMS_ERR_INVALID);

    const nmms_formula_t *null_slot[1] = {NULL};
    nmms_sequent_t s_null_f = {null_slot, 1u, NULL, 0u};
    CHECK(nmms_decide(&empty_b, &s_null_f, &out) == NMMS_ERR_INVALID);

    nmms_formula_t bad_neg = {NMMS_NEG, {NULL, 0u}, NULL, NULL};
    const nmms_formula_t *ant_bn[1] = {&bad_neg};
    nmms_sequent_t s_bn = {ant_bn, 1u, NULL, 0u};
    CHECK(nmms_decide(&empty_b, &s_bn, &out) == NMMS_ERR_INVALID);

    nmms_formula_t p = {NMMS_ATOM, {"p", 1u}, NULL, NULL};
    nmms_formula_t bad_conj = {NMMS_CONJ, {NULL, 0u}, &p, NULL};
    const nmms_formula_t *ant_bc[1] = {&bad_conj};
    nmms_sequent_t s_bc = {ant_bc, 1u, NULL, 0u};
    CHECK(nmms_decide(&empty_b, &s_bc, &out) == NMMS_ERR_INVALID);

    nmms_formula_t bad_kind = {(nmms_formula_kind_t)99, {NULL, 0u}, NULL, NULL};
    const nmms_formula_t *ant_bk[1] = {&bad_kind};
    nmms_sequent_t s_bk = {ant_bk, 1u, NULL, 0u};
    CHECK(nmms_decide(&empty_b, &s_bk, &out) == NMMS_ERR_INVALID);

    nmms_entry_t bad_rob = {NULL, 0u, NULL, 0u, (nmms_rob_kind_t)7, {NULL, 0u, NULL, 0u, NULL, 0u}};
    nmms_base_t b_rob = {&bad_rob, 1u};
    CHECK(nmms_decide(&b_rob, &empty_s, &out) == NMMS_ERR_INVALID);

    nmms_entry_t bad_guard = {NULL, 0u, NULL, 0u, NMMS_ROB_GUARDED, {NULL, 1u, NULL, 0u, NULL, 0u}};
    nmms_base_t b_guard = {&bad_guard, 1u};
    CHECK(nmms_decide(&b_guard, &empty_s, &out) == NMMS_ERR_INVALID);
}

static void test_structured_cycles_depth_and_dag(void) {
    nmms_base_t empty_b = {NULL, 0u};
    nmms_eval_out_t out;

    nmms_formula_t cyc1 = {NMMS_NEG, {NULL, 0u}, NULL, NULL};
    cyc1.left = &cyc1;
    const nmms_formula_t *ac1[1] = {&cyc1};
    nmms_sequent_t sc1 = {ac1, 1u, NULL, 0u};
    CHECK(nmms_decide(&empty_b, &sc1, &out) == NMMS_ERR_INVALID);

    nmms_formula_t cyc_a = {NMMS_NEG, {NULL, 0u}, NULL, NULL};
    nmms_formula_t cyc_b = {NMMS_NEG, {NULL, 0u}, &cyc_a, NULL};
    cyc_a.left = &cyc_b;
    const nmms_formula_t *ac2[1] = {&cyc_a};
    nmms_sequent_t sc2 = {ac2, 1u, NULL, 0u};
    CHECK(nmms_decide(&empty_b, &sc2, &out) == NMMS_ERR_INVALID);

    nmms_formula_t deep[NMMS_MAX_DEPTH + 3u];
    deep[0] = (nmms_formula_t){NMMS_ATOM, {"p", 1u}, NULL, NULL};
    for (size_t i = 1u; i < NMMS_MAX_DEPTH + 3u; i++) {
        deep[i] = (nmms_formula_t){NMMS_NEG, {NULL, 0u}, &deep[i - 1u], NULL};
    }
    const nmms_formula_t *ad[1] = {&deep[NMMS_MAX_DEPTH + 2u]};
    nmms_sequent_t sd = {ad, 1u, NULL, 0u};
    CHECK(nmms_decide(&empty_b, &sd, &out) == NMMS_ERR_INVALID);

    nmms_formula_t dag[33];
    dag[0] = (nmms_formula_t){NMMS_ATOM, {"p", 1u}, NULL, NULL};
    for (size_t i = 1u; i < 33u; i++) {
        dag[i] = (nmms_formula_t){NMMS_CONJ, {NULL, 0u}, &dag[i - 1u], &dag[i - 1u]};
    }
    const nmms_formula_t *adag[1] = {&dag[32]};
    nmms_sequent_t sdag = {adag, 1u, NULL, 0u};
    CHECK(nmms_decide(&empty_b, &sdag, &out) == NMMS_ERR_INVALID);
}

static void test_flat_2000_negations_and_limits(void) {
    enum { N = 2000 };
    char (*names)[16] = (char (*)[16])calloc(N, 16u);
    nmms_formula_t *atoms = (nmms_formula_t *)calloc(N, sizeof(nmms_formula_t));
    nmms_formula_t *negs = (nmms_formula_t *)calloc(N, sizeof(nmms_formula_t));
    const nmms_formula_t **ant = (const nmms_formula_t **)calloc(N, sizeof(const nmms_formula_t *));
    CHECK(names && atoms && negs && ant);
    for (size_t i = 0; i < N; i++) {
        int n = snprintf(names[i], 16u, "a%zu", i);
        atoms[i] = (nmms_formula_t){NMMS_ATOM, {names[i], (size_t)n}, NULL, NULL};
        negs[i] = (nmms_formula_t){NMMS_NEG, {NULL, 0u}, &atoms[i], NULL};
        ant[i] = &negs[i];
    }
    nmms_base_t empty_b = {NULL, 0u};
    nmms_sequent_t seq = {ant, N, NULL, 0u};
    nmms_eval_out_t out;
    CHECK(nmms_decide(&empty_b, &seq, &out) == 0);
    CHECK(out.derivable == false && out.refute_ok == true && out.refute_len == N);
    free(ant);
    free(negs);
    free(atoms);
    free(names);

    /* 3^25 disjunction blowup over tautological base -> NMMS_ERR_LIMIT. */
    nmms_entry_t mono_all = {NULL, 0u, NULL, 0u, NMMS_ROB_MONOTONE, {NULL, 0u, NULL, 0u, NULL, 0u}};
    nmms_base_t all_b = {&mono_all, 1u};
    char dnames[50][8];
    nmms_formula_t datoms[50];
    nmms_formula_t disjs[25];
    const nmms_formula_t *dant[25];
    for (size_t i = 0; i < 25u; i++) {
        int n0 = snprintf(dnames[2u * i], 8u, "p%zu", i);
        int n1 = snprintf(dnames[2u * i + 1u], 8u, "q%zu", i);
        datoms[2u * i] = (nmms_formula_t){NMMS_ATOM, {dnames[2u * i], (size_t)n0}, NULL, NULL};
        datoms[2u * i + 1u] = (nmms_formula_t){
            NMMS_ATOM, {dnames[2u * i + 1u], (size_t)n1}, NULL, NULL};
        disjs[i] = (nmms_formula_t){
            NMMS_DISJ, {NULL, 0u}, &datoms[2u * i], &datoms[2u * i + 1u]};
        dant[i] = &disjs[i];
    }
    nmms_sequent_t blow = {dant, 25u, NULL, 0u};
    CHECK(nmms_decide(&all_b, &blow, &out) == NMMS_ERR_LIMIT);
}

static void test_arena_cap_and_degree_limit(void) {
    /* 20,000 left disjunctions hit 64 MiB arena cap -> NMMS_ERR_OOM cleanly. */
    enum { M = 20000 };
    nmms_formula_t pa = {NMMS_ATOM, {"p", 1u}, NULL, NULL};
    nmms_formula_t qa = {NMMS_ATOM, {"q", 1u}, NULL, NULL};
    char (*anames)[16] = (char (*)[16])calloc(M, 16u);
    nmms_formula_t *atoms = (nmms_formula_t *)calloc(M, sizeof(nmms_formula_t));
    nmms_formula_t *disjs = (nmms_formula_t *)calloc(M, sizeof(nmms_formula_t));
    const nmms_formula_t **ant = (const nmms_formula_t **)calloc(M, sizeof(const nmms_formula_t *));
    CHECK(anames && atoms && disjs && ant);
    for (size_t i = 0; i < M; i++) {
        int n = snprintf(anames[i], 16u, "x%zu", i);
        atoms[i] = (nmms_formula_t){NMMS_ATOM, {anames[i], (size_t)n}, NULL, NULL};
        disjs[i] = (nmms_formula_t){NMMS_DISJ, {NULL, 0u}, &atoms[i], (i & 1u) ? &pa : &qa};
        ant[i] = &disjs[i];
    }
    nmms_base_t empty_b = {NULL, 0u};
    nmms_sequent_t big_d = {ant, M, NULL, 0u};
    nmms_eval_out_t out;
    CHECK(nmms_decide(&empty_b, &big_d, &out) == NMMS_ERR_OOM);
    free(ant);
    free(disjs);
    free(atoms);
    free(anames);

    /* Multi-cut degree query with 12 left disjunctions + 200 weights -> NMMS_ERR_LIMIT. */
    nmms_entry_t entries[200];
    char wbuf[200][16];
    const char *wptrs[200];
    for (size_t i = 0; i < 200u; i++) {
        entries[i] = (nmms_entry_t){NULL, 0u, NULL, 0u, NMMS_ROB_MONOTONE,
                                    {NULL, 0u, NULL, 0u, NULL, 0u}};
        snprintf(wbuf[i], sizeof(wbuf[i]), "%zu/200", i + 1u);
        wptrs[i] = wbuf[i];
    }
    nmms_base_t wbase = {entries, 200u};
    char dnames[24][8];
    nmms_formula_t datoms[24];
    nmms_formula_t d12[12];
    const nmms_formula_t *dant[12];
    for (size_t i = 0; i < 12u; i++) {
        int n0 = snprintf(dnames[2u * i], 8u, "p%zu", i);
        int n1 = snprintf(dnames[2u * i + 1u], 8u, "q%zu", i);
        datoms[2u * i] = (nmms_formula_t){NMMS_ATOM, {dnames[2u * i], (size_t)n0}, NULL, NULL};
        datoms[2u * i + 1u] = (nmms_formula_t){
            NMMS_ATOM, {dnames[2u * i + 1u], (size_t)n1}, NULL, NULL};
        d12[i] = (nmms_formula_t){NMMS_DISJ, {NULL, 0u}, &datoms[2u * i], &datoms[2u * i + 1u]};
        dant[i] = &d12[i];
    }
    nmms_sequent_t s12 = {dant, 12u, NULL, 0u};
    char deg_buf[96];
    CHECK(nmms_decide_weighted_degree(&wbase, wptrs, &s12, deg_buf, sizeof(deg_buf))
          == NMMS_ERR_LIMIT);
}

static void test_hardening_internals(void) {
    /* Checked multiplication overflow and 64 MiB arena cap + steady 1 MiB slab growth. */
    nmms_arena_t a;
    nmms_arena_init(&a);
    for (size_t i = 0; i < 10u; i++) {
        CHECK(nmms_arena_alloc(&a, 512u * 1024u) != NULL);
    }
    CHECK(a.head->cap == (1u << 20));
    CHECK(nmms_arena_alloc(&a, NMMS_MAX_ARENA_BYTES) == NULL && a.oom == 1);
    nmms_arena_destroy(&a);

    nmms_arena_init(&a);
    CHECK(nmms_arena_calloc(&a, (SIZE_MAX / 2u) + 1u, 2u) == NULL && a.oom == 1);

    /* OOM during nmms_check_cert & closure checkers must return NMMS_ERR_OOM. */
    nmms_formula_t fp = {NMMS_ATOM, {"p", 1u}, NULL, NULL};
    nmms_str_t p_s[1] = {{"p", 1u}};
    nmms_entry_t e = {p_s, 1u, p_s, 1u, NMMS_ROB_EXACT, {NULL, 0u, NULL, 0u, NULL, 0u}};
    nmms_base_t base = {&e, 1u};
    nmms_compiled_base_t cb = {&base, false, NULL, 0u, NULL};
    const nmms_formula_t *side[1] = {&fp};
    nmms_sequent_t seq = {side, 1u, side, 1u};
    nmms_cert_t ax_cert = {true, false, false, NULL, {NULL, NULL, NULL}};
    CHECK(nmms_check_cert(&a, &cb, &ax_cert, &seq) == NMMS_ERR_OOM);

    char reason[NMMS_ERR_CAP];
    reason[0] = '\0';
    nmms_closure_req_t req = {&base, side, 1u, NULL, 0u, p_s, 1u, &fp};
    CHECK(nmms_check_derivation(&a, &req, reason) == NMMS_ERR_OOM);
    nmms_formula_t fq = {NMMS_ATOM, {"q", 1u}, NULL, NULL};
    nmms_closure_req_t ref_req = {&base, side, 1u, NULL, 0u, p_s, 1u, &fq};
    CHECK(nmms_check_closure_refutation(&a, &ref_req, reason) == NMMS_ERR_OOM);
    nmms_arena_destroy(&a);

    /* UTF-8 truncation helper on 2-, 3-, and 4-byte cut boundaries. */
    char t2[4] = {'a', (char)0xc3, '\0', '\0'};
    nmms_utf8_trunc(t2);
    CHECK(strcmp(t2, "a") == 0 && nmms_valid_utf8(t2, strlen(t2)));
    char t3[4] = {'a', (char)0xe2, (char)0x82, '\0'};
    nmms_utf8_trunc(t3);
    CHECK(strcmp(t3, "a") == 0 && nmms_valid_utf8(t3, strlen(t3)));
    char t4[5] = {'a', (char)0xf0, (char)0x9f, (char)0x98, '\0'};
    nmms_utf8_trunc(t4);
    CHECK(strcmp(t4, "a") == 0 && nmms_valid_utf8(t4, strlen(t4)));

    /* Overlong line > 4 MiB rejected cleanly. */
    size_t big_len = NMMS_MAX_LINE_BYTES + 2u;
    char *big = (char *)malloc(big_len + 1u);
    CHECK(big != NULL);
    memset(big, ' ', NMMS_MAX_LINE_BYTES);
    big[NMMS_MAX_LINE_BYTES] = '{';
    big[NMMS_MAX_LINE_BYTES + 1u] = '}';
    big[big_len] = '\0';
    char *res = nmms_eval_json(big, big_len);
    CHECK(res != NULL && strstr(res, "--max-line-bytes 4194304") != NULL);
    nmms_free(res);
    free(big);
}

static void test_budget_and_json_oom(void) {
    /* Fast-path guard pairs & compile_base charge work budget; cert returns NMMS_ERR_LIMIT. */
    nmms_str_t z_s[1] = {{"z", 1u}};
    nmms_excl_pair_t zpair = {z_s, 1u, z_s, 1u};
    nmms_excl_pair_t zpairs[10];
    for (size_t i = 0; i < 10u; i++) {
        zpairs[i] = zpair;
    }
    nmms_entry_t ge = {NULL, 0u, NULL, 0u, NMMS_ROB_GUARDED, {NULL, 0u, NULL, 0u, zpairs, 10u}};
    nmms_base_t gb = {&ge, 1u};
    nmms_compiled_base_t cb;
    nmms_arena_t a;
    nmms_arena_init(&a);
    a.work_rem = 2u;
    CHECK(nmms_compile_base(&a, &gb, &cb) == NMMS_ERR_LIMIT && a.limit_hit == 1);
    nmms_arena_destroy(&a);

    nmms_arena_init(&a);
    CHECK(nmms_compile_base(&a, &gb, &cb) == 0 && cb.use_mask);
    a.work_rem = 5u;
    nmms_sequent_t empty_s = {NULL, 0u, NULL, 0u};
    nmms_cert_t ax_cert = {true, false, false, NULL, {NULL, NULL, NULL}};
    CHECK(nmms_check_cert(&a, &cb, &ax_cert, &empty_s) == NMMS_ERR_LIMIT && a.limit_hit == 1);
    nmms_arena_destroy(&a);

    /* JSON duplicate-key check OOM must report "out of memory", not duplicate key. */
    nmms_arena_init(&a);
    const char *obj20 =
        "{\"a\":1,\"b\":1,\"c\":1,\"d\":1,\"e\":1,\"f\":1,\"g\":1,\"h\":1,\"i\":1,\"j\":1,"
        "\"k\":1,\"l\":1,\"m\":1,\"n\":1,\"o\":1,\"p\":1,\"q\":1,\"r\":1}";
    a.total_bytes = NMMS_MAX_ARENA_BYTES - 1024u;
    nmms_json_t *root = NULL;
    char err[NMMS_ERR_CAP];
    int jrc = nmms_json_parse(&a, obj20, strlen(obj20), &root, err);
    CHECK(jrc != 0 && strstr(err, "out of memory") != NULL);
    nmms_arena_destroy(&a);
}

int main(void) {
    test_json_abi();
    test_structured_api();
    test_structured_invalid_pointers();
    test_structured_cycles_depth_and_dag();
    test_flat_2000_negations_and_limits();
    test_arena_cap_and_degree_limit();
    test_hardening_internals();
    test_budget_and_json_oom();
    printf("nmms_test: all checks passed (version %s)\n", nmms_version());
    return 0;
}
