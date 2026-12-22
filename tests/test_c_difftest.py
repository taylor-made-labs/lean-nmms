"""Differential verification, hardening regressions, and latency benchmark: C99 vs nmms-lean."""

from __future__ import annotations

import ctypes
import hashlib
import json
import os
import random
import statistics
import subprocess
import sys
import threading
import time
import unittest
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
C_DIR = ROOT / "c"
sys.path.insert(0, str(C_DIR / "python"))
sys.path.insert(0, str(ROOT / "difftest"))
sys.path.insert(0, str(ROOT / "tests"))

import c_difftest_gen as gen  # noqa: E402
import nmms_c  # noqa: E402

LEAN_EXE = Path(os.environ.get("NMMS_LEAN_EXE", "/usr/local/bin/nmms-lean"))


def _build_libnmms() -> Path:
    proc = subprocess.run(
        ["make", "-C", str(C_DIR), "all"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(f"make -C c all failed:\n{proc.stdout}\n{proc.stderr}")
    lib_path = C_DIR / "libnmms.so"
    if not lib_path.is_file():
        raise AssertionError(f"missing built library: {lib_path}")
    return lib_path


def _run_lean_raw_lines(raw_lines: list[bytes], timeout: float = 180.0) -> list[dict[str, Any]]:
    payload = b"".join(line if line.endswith(b"\n") else line + b"\n" for line in raw_lines)
    proc = subprocess.run(
        [str(LEAN_EXE)],
        input=payload,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(f"nmms-lean exited {proc.returncode}: {proc.stderr.decode()}")
    lines = [ln for ln in proc.stdout.decode("utf-8").split("\n") if ln]
    if len(lines) != len(raw_lines):
        raise AssertionError(f"expected {len(raw_lines)} Lean answers, got {len(lines)}")
    return [json.loads(ln) for ln in lines]


def _compare_pair(idx: int, c_out: dict[str, Any], lean_out: dict[str, Any]) -> str | None:
    c_err = "error" in c_out
    l_err = "error" in lean_out
    if c_err != l_err:
        return f"#{idx} error mismatch: c={c_out} lean={lean_out}"
    if c_err:
        if ("id" in c_out) != ("id" in lean_out):
            return f"#{idx} error id-presence mismatch: c={c_out} lean={lean_out}"
        if "id" in c_out and c_out["id"] != lean_out["id"]:
            return f"#{idx} error id mismatch: c={c_out} lean={lean_out}"
        return None
    for key in ("id", "derivable", "refute_ok", "refute_len", "cert_ok", "degree", "threshold"):
        if (key in c_out) != (key in lean_out) or c_out.get(key) != lean_out.get(key):
            return f"#{idx} field {key!r} mismatch: c={c_out} lean={lean_out}"
    return None


class TestCNmmsDifferential(unittest.TestCase):
    lib: Any = None

    @classmethod
    def setUpClass(cls) -> None:
        if not LEAN_EXE.is_file():
            raise AssertionError(f"nmms-lean binary required at {LEAN_EXE}")
        env_lib = os.environ.get("NMMS_LIB_PATH")
        lib_path = Path(env_lib) if env_lib else _build_libnmms()
        cls.lib = nmms_c.load_libnmms(lib_path)

    def _assert_matches_lean(self, queries: list[dict[str, Any] | bytes | str]) -> list[dict]:
        raw = [gen.encode_query(q) for q in queries]
        lean_outs = _run_lean_raw_lines(raw)
        c_outs = [nmms_c.eval_json(r, lib=self.lib) for r in raw]
        diffs = []
        for idx, (c_out, l_out) in enumerate(zip(c_outs, lean_outs, strict=True)):
            msg = _compare_pair(idx, c_out, l_out)
            if msg is not None:
                diffs.append(msg)
        self.assertEqual(diffs[:5], [], f"{len(diffs)} disagreements out of {len(raw)}")
        return c_outs

    def test_containment_and_guarded_edge_cases(self) -> None:
        p, q, r, s = ({"atom": a} for a in ("p", "q", "r", "s"))
        empty_b = {"language": ["p", "q"], "consequences": []}
        guarded_b = {
            "language": ["p", "q", "r", "s"],
            "consequences": [
                {
                    "antecedent": ["p"],
                    "consequent": ["q"],
                    "robustness": {
                        "kind": "guarded",
                        "unless": {
                            "antecedent": ["r", "outside"],
                            "consequent": ["s"],
                            "pairs": [{"antecedent": ["q"], "consequent": ["p"]}],
                        },
                    },
                }
            ],
        }
        cases: list[dict[str, Any] | bytes] = [
            {"id": "no-co", "base": empty_b, "antecedent": [p], "consequent": [p]},
            {"id": "g-ok", "base": guarded_b, "antecedent": [p], "consequent": [q]},
            {"id": "g-ant-def", "base": guarded_b, "antecedent": [p, r], "consequent": [q]},
            {"id": "g-con-def", "base": guarded_b, "antecedent": [p], "consequent": [q, s]},
            {"id": "g-pair-def", "base": guarded_b, "antecedent": [p, q], "consequent": [q, p]},
        ]
        by_id = {o["id"]: o for o in self._assert_matches_lean(cases)}
        self.assertIs(by_id["no-co"]["derivable"], False)
        self.assertIs(by_id["g-ok"]["derivable"], True)
        self.assertIs(by_id["g-ant-def"]["derivable"], False)
        self.assertIs(by_id["g-con-def"]["derivable"], False)
        self.assertIs(by_id["g-pair-def"]["derivable"], False)

    def test_possibilistic_and_40digit_edge_cases(self) -> None:
        p, q, r, s = ({"atom": a} for a in ("p", "q", "r", "s"))
        w_base = {
            "language": ["p", "q", "r", "s"],
            "consequences": [
                {"antecedent": ["p"], "consequent": ["q"], "weight": "1"},
                {"antecedent": ["p"], "consequent": ["r"], "weight": "1/2"},
                {"antecedent": ["p"], "consequent": ["q", "r"], "weight": "2/4"},
                {"antecedent": ["r"], "consequent": ["s"], "weight": "00/05"},
            ],
        }
        n40_hi, n40_lo, d40 = "9" * 39 + "8", "9" * 39 + "7", "9" * 40
        w40_base = {
            "consequences": [
                {"antecedent": ["p"], "consequent": ["q"], "weight": f"{n40_hi}/{d40}"},
                {"antecedent": ["q"], "consequent": ["r"], "weight": f"{n40_lo}/{d40}"},
            ]
        }
        cases: list[dict[str, Any] | bytes] = [
            gen.mk_q("deg-tie", w_base, [p], [{"conj": [q, r]}], degree=True),
            gen.mk_q("deg-zero", w_base, [r], [s], degree=True),
            gen.mk_q("deg-none", w_base, [q], [p], degree=True),
            gen.mk_q("w40-hi", w40_base, [p], [q], threshold=f"{n40_hi}/{d40}"),
            gen.mk_q("w40-gt", w40_base, [q], [r], threshold=f"{n40_hi}/{d40}"),
            gen.mk_q("w40-eq", w40_base, [q], [r], threshold=f"{n40_lo}/{d40}"),
            gen.mk_q("w40-deg", w40_base, [p], [q], degree=True),
        ]
        by_id = {o["id"]: o for o in self._assert_matches_lean(cases)}
        self.assertEqual(by_id["deg-tie"]["degree"], "2/4")
        self.assertEqual(by_id["deg-zero"]["degree"], "0/5")
        self.assertIsNone(by_id["deg-none"]["degree"])
        self.assertIs(by_id["w40-hi"]["derivable"], True)
        self.assertIs(by_id["w40-gt"]["derivable"], False)
        self.assertIs(by_id["w40-eq"]["derivable"], True)
        self.assertEqual(by_id["w40-deg"]["degree"], f"{n40_hi}/{d40}")

    def test_unicode_cert_and_large_base_edge_cases(self) -> None:
        p, q = {"atom": "p"}, {"atom": "q"}
        conj_pq = {"conj": [p, q]}
        keep_cert = {
            "side": "L",
            "principal": conj_pq,
            "keep": True,
            "premises": [
                {"side": "L", "principal": conj_pq, "keep": False, "premises": [{"ax": True}]}
            ],
        }
        big_atoms = [f"a{i}" for i in range(75)]
        big_base = {
            "language": big_atoms,
            "consequences": [
                {"antecedent": ["a0", "a70"], "consequent": ["a74"], "robustness": "monotone"}
            ],
        }
        cases: list[dict[str, Any] | bytes] = [
            {
                "id": "keep-cert",
                "base": {"consequences": [{"antecedent": ["p", "q"], "consequent": ["q"]}]},
                "antecedent": [conj_pq],
                "consequent": [q],
                "cert": keep_cert,
            },
            {
                "id": "emoji-same",
                "base": {"consequences": [{"antecedent": ["\U0001f600"], "consequent": ["q"]}]},
                "antecedent": [{"atom": "\U0001f600"}],
                "consequent": [q],
            },
            {
                "id": "emoji-diff",
                "base": {"consequences": [{"antecedent": ["\U0001f600"], "consequent": ["q"]}]},
                "antecedent": [{"atom": "\U0001f601"}],
                "consequent": [q],
            },
            b'{"id":"nul-eq","base":{"consequences":[{"antecedent":["a\\u0000b"],"consequent":["q"]}]},"antecedent":[{"atom":"a\\u0000b"}],"consequent":[{"atom":"q"}]}',
            b'{"id":"nul-ne","base":{"consequences":[{"antecedent":["a\\u0000b"],"consequent":["q"]}]},"antecedent":[{"atom":"a\\u0000c"}],"consequent":[{"atom":"q"}]}',
            {
                "id": "big75-ok",
                "base": big_base,
                "antecedent": [{"atom": "a0"}, {"atom": "a70"}, {"atom": "a5"}],
                "consequent": [{"atom": "a74"}],
            },
            {
                "id": "big75-no",
                "base": big_base,
                "antecedent": [{"atom": "a0"}],
                "consequent": [{"atom": "a74"}],
            },
        ]
        by_id = {o["id"]: o for o in self._assert_matches_lean(cases)}
        self.assertIs(by_id["keep-cert"]["cert_ok"], True)
        self.assertIs(by_id["big75-ok"]["derivable"], True)
        self.assertIs(by_id["big75-no"]["derivable"], False)

    def test_closure_and_batch_jsonl_match_lean(self) -> None:
        a, b, c = ({"atom": x} for x in ("a", "b", "c"))
        base = {
            "language": ["a", "b", "c"],
            "consequences": [
                {"antecedent": ["a"], "consequent": ["b"]},
                {"antecedent": ["b"], "consequent": ["c"]},
            ],
        }
        bound = {"op": "closure", "base": base, "initial_premises": [a], "claim": c}
        canon = json.dumps(bound, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        req_hash = hashlib.sha256(canon.encode("utf-8")).hexdigest()
        good_req = {
            **bound,
            "id": "cl-ok",
            "request_hash": req_hash,
            "certificate": {
                "kind": "derivation",
                "steps": [
                    {"premises": [a], "conclusion": b, "cert": {"ax": True}},
                    {"premises": [b], "conclusion": c, "cert": {"ax": True}},
                ],
            },
        }
        bad_hash_req = {**good_req, "id": "cl-bad-hash", "request_hash": "0" * 64}
        lean_outs = _run_lean_raw_lines(
            [gen.encode_query(good_req), gen.encode_query(bad_hash_req)]
        )
        batch_bytes = (
            b"\n" + gen.encode_query(good_req) + b"\r\n  \n" + gen.encode_query(bad_hash_req)
        )
        c_outs = nmms_c.eval_batch_jsonl(batch_bytes, lib=self.lib)
        self.assertEqual(len(c_outs), 2)
        for c_o, l_o in zip(c_outs, lean_outs, strict=True):
            self.assertEqual(c_o["accepted"], l_o["accepted"])
            self.assertEqual(c_o["in_closure"], l_o["in_closure"])
            self.assertEqual(c_o["request_hash"], l_o["request_hash"])

    def test_hardening_utf8_truncation_and_line_limit(self) -> None:
        euro_q = json.dumps(
            {
                "id": "euro100",
                "base": {"language": ["p"], "consequences": []},
                "antecedent": [{"atom": "\u20ac" * 100}],
                "consequent": [],
            },
            ensure_ascii=False,
        ).encode("utf-8")
        emoji_q = json.dumps(
            {
                "id": "emoji100",
                "base": {"language": ["p"], "consequences": []},
                "antecedent": [{"atom": "\U0001f600" * 100}],
                "consequent": [],
            },
            ensure_ascii=False,
        ).encode("utf-8")
        over_line = b" " * 4_194_304 + b"{}"
        exact_line = b" " * 4_194_302 + b"{}"
        outs = self._assert_matches_lean([euro_q, emoji_q, over_line, exact_line])
        self.assertEqual(outs[0]["id"], "euro100")
        self.assertIn("error", outs[0])
        self.assertEqual(outs[1]["id"], "emoji100")
        self.assertIn("error", outs[1])
        self.assertNotIn("id", outs[2])
        self.assertIn("4194304", outs[2]["error"])
        self.assertEqual(outs[3]["id"], None)
        self.assertIn("error", outs[3])

    def test_hardening_u2028_jsonl_batch(self) -> None:
        u2028_lines = [
            json.dumps(
                {
                    "id": f"sep{ch}end",
                    "base": {"consequences": []},
                    "antecedent": [],
                    "consequent": [],
                },
                ensure_ascii=False,
            ).encode("utf-8")
            for ch in ("\u2028", "\u2029", "\u0085")
        ]
        lean_sep = _run_lean_raw_lines(u2028_lines)
        c_sep = nmms_c.eval_batch_jsonl(b"\n".join(u2028_lines) + b"\n", lib=self.lib)
        self.assertEqual(len(c_sep), 3)
        for idx, (c_o, l_o) in enumerate(zip(c_sep, lean_sep, strict=True)):
            self.assertIsNone(_compare_pair(idx, c_o, l_o))

    def test_hardening_canonical_json_exponents(self) -> None:
        raw_cl: list[bytes] = []
        for tok, expected_num in [
            ("1e1", "10"),
            ("1.5e1", "15"),
            ("0.01e2", "1"),
            ("-0e2", "0"),
            ("1.5", "0"),
            ("1e-1", "0"),
            ("10e-1", "0"),
        ]:
            canon = (
                '{"base":{"consequences":[],"meta":'
                + expected_num
                + '},"claim":{"atom":"p"},"initial_premises":[{"atom":"p"}],"op":"closure"}'
            )
            h = hashlib.sha256(canon.encode("utf-8")).hexdigest()
            raw_cl.append(
                (
                    '{"op":"closure","id":"'
                    + tok
                    + '","request_hash":"'
                    + h
                    + '","base":{"meta":'
                    + tok
                    + ',"consequences":[]},"initial_premises":[{"atom":"p"}],'
                    + '"claim":{"atom":"p"},"certificate":{"kind":"derivation","steps":[]}}'
                ).encode("utf-8")
            )
        lean_cl = _run_lean_raw_lines(raw_cl)
        c_cl = nmms_c.eval_batch_jsonl(b"\n".join(raw_cl) + b"\n", lib=self.lib)
        for c_o, l_o in zip(c_cl, lean_cl, strict=True):
            self.assertEqual("error" in c_o, "error" in l_o, f"c={c_o} lean={l_o}")
            if "error" not in c_o:
                self.assertEqual(c_o["accepted"], l_o["accepted"])
                self.assertEqual(c_o["in_closure"], l_o["in_closure"])
        for i in range(4):
            self.assertIs(c_cl[i]["accepted"], True)
        for i in range(4, 7):
            self.assertIn("error", c_cl[i])

    def test_hardening_2000_negations_and_2000_base_entries(self) -> None:
        neg_q = {
            "id": "neg2000",
            "base": {"consequences": []},
            "antecedent": [{"neg": {"atom": f"a{i}"}} for i in range(2000)],
            "consequent": [],
        }
        t0 = time.perf_counter()
        neg_out = nmms_c.eval_json(neg_q, lib=self.lib)
        neg_ms = (time.perf_counter() - t0) * 1000.0
        self.assertIs(neg_out["derivable"], False)
        self.assertIs(neg_out["refute_ok"], True)
        self.assertEqual(neg_out["refute_len"], 2000)
        self.assertLess(neg_ms, 500.0)

        entries = [{"antecedent": [f"a{i}"], "consequent": [f"b{i}"]} for i in range(2000)]
        big_q = gen.encode_query(
            {
                "id": "big2000",
                "base": {"consequences": entries},
                "antecedent": [{"atom": "a1999"}],
                "consequent": [{"atom": "b1999"}],
            }
        )
        t1 = time.perf_counter()
        big_out = nmms_c.eval_json(big_q, lib=self.lib)
        dup_ms = (time.perf_counter() - t1) * 1000.0
        self.assertIs(big_out["derivable"], True)
        self.assertLess(dup_ms, 50.0, f"2000-entry duplicate check took {dup_ms:.2f}ms")

        dup_entries = [*entries, {"antecedent": ["a0", "a0"], "consequent": ["b0"]}]
        dup_out = nmms_c.eval_json(
            {
                "id": "dup2001",
                "base": {"consequences": dup_entries},
                "antecedent": [{"atom": "a0"}],
                "consequent": [{"atom": "b0"}],
            },
            lib=self.lib,
        )
        self.assertIn("error", dup_out)

    def test_hardening_structured_api_invalid_inputs(self) -> None:
        decide = self.lib.nmms_decide
        decide.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
        decide.restype = ctypes.c_int
        deg_fn = self.lib.nmms_decide_weighted_degree
        deg_fn.argtypes = [
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.c_size_t,
        ]
        deg_fn.restype = ctypes.c_int

        empty_b = gen.CBase(None, 0)
        empty_s = gen.CSequent(None, 0, None, 0)
        out = gen.CEvalOut()
        self.assertEqual(
            decide(ctypes.byref(gen.CBase(None, 1)), ctypes.byref(empty_s), ctypes.byref(out)), -1
        )
        self.assertEqual(
            decide(
                ctypes.byref(empty_b),
                ctypes.byref(gen.CSequent(None, 1, None, 0)),
                ctypes.byref(out),
            ),
            -1,
        )

        bad_neg = gen.CFormula(1, gen.CStr(None, 0), None, None)
        arr_bn = (ctypes.c_void_p * 1)(ctypes.addressof(bad_neg))
        s_bn = gen.CSequent(ctypes.addressof(arr_bn), 1, None, 0)
        self.assertEqual(decide(ctypes.byref(empty_b), ctypes.byref(s_bn), ctypes.byref(out)), -1)

        cyc = gen.CFormula(1, gen.CStr(None, 0), None, None)
        cyc.left = ctypes.addressof(cyc)
        arr_cyc = (ctypes.c_void_p * 1)(ctypes.addressof(cyc))
        s_cyc = gen.CSequent(ctypes.addressof(arr_cyc), 1, None, 0)
        self.assertEqual(decide(ctypes.byref(empty_b), ctypes.byref(s_cyc), ctypes.byref(out)), -1)

        buf = ctypes.create_string_buffer(32)
        self.assertEqual(deg_fn(ctypes.byref(empty_b), None, ctypes.byref(empty_s), None, 32), -1)
        self.assertEqual(
            deg_fn(ctypes.byref(empty_b), None, ctypes.byref(empty_s), ctypes.addressof(buf), 0), -1
        )

    def test_hardening_thread_safety(self) -> None:
        results: list[bool] = []
        lock = threading.Lock()
        q = {"id": "thr", "base": {"consequences": []}, "antecedent": [], "consequent": []}

        def worker() -> None:
            lib = nmms_c.load_libnmms()
            r = nmms_c.eval_json(q, lib=lib)
            with lock:
                results.append(r["derivable"] is False)

        threads = [threading.Thread(target=worker) for _ in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(results, [True] * 8)

    def test_hardening_arena_cap_work_budget_and_json_dups(self) -> None:
        t0 = time.perf_counter()
        disj_out = nmms_c.eval_json(gen.make_20k_disj_query(), lib=self.lib)
        disj_ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(disj_out.get("id"), "disj20k")
        self.assertIn("error", disj_out)
        self.assertLess(disj_ms, 500.0, f"20k disj took {disj_ms:.1f}ms")

        t1 = time.perf_counter()
        deg_out = nmms_c.eval_json(gen.make_degree_blowup_query(), lib=self.lib)
        deg_ms = (time.perf_counter() - t1) * 1000.0
        self.assertEqual(deg_out.get("id"), "deg-blowup")
        self.assertIn("limit", deg_out.get("error", ""))
        self.assertLess(deg_ms, 500.0, f"degree blowup took {deg_ms:.1f}ms")

        t2 = time.perf_counter()
        cl_out = nmms_c.eval_json(gen.make_closure_work_limit_query(), lib=self.lib)
        cl_ms = (time.perf_counter() - t2) * 1000.0
        self.assertEqual(cl_out.get("id"), "cl-work-limit")
        self.assertIn("limit", cl_out.get("error", ""))
        self.assertLess(cl_ms, 500.0, f"closure budget check took {cl_ms:.1f}ms")

        many = ",".join(f'"k{i}":1' for i in range(200))
        ok_obj = (
            '{"id":"ok-obj","base":{"consequences":[]},"antecedent":[],"consequent":[],'
            + many
            + "}"
        ).encode()
        dup_obj = ('{"id":"dup-obj",' + many + ',"k0":2}').encode()
        self.assertIs(nmms_c.eval_json(ok_obj, lib=self.lib)["derivable"], False)
        self.assertIn("repeats a key", nmms_c.eval_json(dup_obj, lib=self.lib)["error"])

    def test_hardening_fast_pairs_and_cut_compile_budget(self) -> None:
        for qid, payload in [
            ("fast-pairs-limit", gen.make_fast_pairs_budget_query()),
            ("cut-compile-limit", gen.make_cut_compile_budget_query()),
        ]:
            t0 = time.perf_counter()
            out = nmms_c.eval_json(payload, lib=self.lib)
            ms = (time.perf_counter() - t0) * 1000.0
            self.assertEqual(out.get("id"), qid)
            self.assertIn("limit", out.get("error", ""))
            self.assertLess(ms, 500.0, f"{qid} took {ms:.1f}ms")

    def test_5000_randomized_differential_queries(self) -> None:
        rng = random.Random(20261222)
        queries = (
            gen.gen_unweighted_queries(rng, 2000)
            + gen.gen_weighted_queries(rng, 1200, 1200)
            + gen.gen_adversarial_queries(rng, 800)
        )
        self.assertGreaterEqual(len(queries), 5000)
        lean_outs = _run_lean_raw_lines(queries, timeout=300.0)
        batch_payload = b"\n".join(queries) + b"\n"
        c_batch = nmms_c.eval_batch_jsonl(batch_payload, lib=self.lib)
        self.assertEqual(len(c_batch), len(queries))
        diffs = []
        for idx, (raw_q, c_out, l_out) in enumerate(zip(queries, c_batch, lean_outs, strict=True)):
            msg = _compare_pair(idx, c_out, l_out)
            if msg is not None:
                diffs.append(msg)
            if idx < 250:
                single = nmms_c.eval_json(raw_q, lib=self.lib)
                smsg = _compare_pair(idx, single, l_out)
                if smsg is not None:
                    diffs.append(f"single {smsg}")
        self.assertEqual(diffs[:5], [], f"{len(diffs)} disagreements out of {len(queries)}")
        print(f"\n[DIFFTEST] {len(queries)} randomized queries vs nmms-lean: 0 disagreements")

    def test_latency_benchmark(self) -> None:
        rng = random.Random(42)
        sample = gen.gen_unweighted_queries(rng, 200)
        for raw in sample[:20]:
            nmms_c.eval_json_raw(raw, lib=self.lib)
        c_us: list[float] = []
        for raw in sample:
            t0 = time.perf_counter_ns()
            nmms_c.eval_json_raw(raw, lib=self.lib)
            c_us.append((time.perf_counter_ns() - t0) / 1000.0)

        proc = subprocess.Popen(
            [str(LEAN_EXE)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        assert proc.stdin is not None and proc.stdout is not None
        lean_pipe_us: list[float] = []
        try:
            for raw in sample:
                t0 = time.perf_counter_ns()
                proc.stdin.write(raw + b"\n")
                proc.stdin.flush()
                proc.stdout.readline()
                lean_pipe_us.append((time.perf_counter_ns() - t0) / 1000.0)
        finally:
            proc.stdin.close()
            proc.stdout.close()
            proc.wait(timeout=30)

        lean_spawn_us: list[float] = []
        for raw in sample[:15]:
            t0 = time.perf_counter_ns()
            subprocess.run([str(LEAN_EXE)], input=raw + b"\n", capture_output=True, check=True)
            lean_spawn_us.append((time.perf_counter_ns() - t0) / 1000.0)

        med_c = statistics.median(c_us)
        med_pipe = statistics.median(lean_pipe_us)
        med_spawn = statistics.median(lean_spawn_us)
        print(
            f"\n[BENCHMARK] median latency per query (N={len(sample)}): "
            f"libnmms.so in-process={med_c:.2f} us | "
            f"nmms-lean persistent pipe={med_pipe:.2f} us ({med_pipe / med_c:.1f}x faster) | "
            f"nmms-lean subprocess={med_spawn:.0f} us ({med_spawn / med_c:.0f}x faster)"
        )
        self.assertLess(med_c, med_spawn)


if __name__ == "__main__":
    unittest.main()
