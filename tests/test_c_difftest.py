"""Differential verification and latency benchmark: in-process C99 libnmms vs nmms-lean."""

from __future__ import annotations

import hashlib
import json
import os
import random
import statistics
import subprocess
import sys
import time
import unittest
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
C_DIR = ROOT / "c"
sys.path.insert(0, str(C_DIR / "python"))
sys.path.insert(0, str(ROOT / "difftest"))

import nmms_c  # noqa: E402
import nmms_reference as ref  # noqa: E402

LEAN_EXE = Path(os.environ.get("NMMS_LEAN_EXE", "/usr/local/bin/nmms-lean"))
ATOMS = ["p", "q", "r", "s"]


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
    lines = [ln for ln in proc.stdout.decode("utf-8").splitlines() if ln.strip()]
    if len(lines) != len(raw_lines):
        raise AssertionError(f"expected {len(raw_lines)} Lean answers, got {len(lines)}")
    return [json.loads(ln) for ln in lines]


def _encode_query(q: dict[str, Any] | bytes | str) -> bytes:
    if isinstance(q, bytes):
        return q
    if isinstance(q, str):
        return q.encode("utf-8")
    return json.dumps(q, separators=(",", ":")).encode("utf-8")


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


def _rand_weight(rng: random.Random) -> str:
    mode = rng.random()
    if mode < 0.15:
        return rng.choice(["0", "1", "0/1", "1/1", "1/2", "2/4", "00/05", "003/007"])
    if mode < 0.75:
        den = rng.randint(1, 25)
        num = rng.randint(0, den)
        return f"{num}/{den}"
    digits = rng.randint(30, 40)
    den_n = rng.randint(10 ** (digits - 1), 10**digits - 1)
    num_n = rng.randint(0, den_n)
    return f"{num_n}/{den_n}"


def _gen_weighted_base(rng: random.Random) -> dict[str, Any]:
    base = ref.gen_base(rng, ATOMS, max_entries=5)
    for entry in base["consequences"]:
        entry["weight"] = _rand_weight(rng)
    return base


def _gen_sequent(rng: random.Random, depth: int = 3, width: int = 3) -> tuple[list, list]:
    ant = [ref.gen_formula(rng, ATOMS, rng.randint(0, depth)) for _ in range(rng.randint(0, width))]
    con = [ref.gen_formula(rng, ATOMS, rng.randint(0, depth)) for _ in range(rng.randint(0, width))]
    lant = ant + [f for f in ant if rng.random() < 0.25]
    lcon = con + [f for f in con if rng.random() < 0.25]
    rng.shuffle(lant)
    rng.shuffle(lcon)
    return lant, lcon


def _gen_unweighted_queries(rng: random.Random, count: int) -> list[bytes]:
    out: list[bytes] = []
    for idx in range(count):
        base = ref.gen_base(rng, ATOMS, max_entries=5)
        if rng.random() < 0.35:
            base = ref.with_containment(base)
        if rng.random() < 0.15 and base["consequences"]:
            entry = base["consequences"][0]
            if entry["robustness"]["kind"] == "guarded":
                entry["robustness"]["unless"]["antecedent"].append("outside_atom")
        ant, con = _gen_sequent(rng)
        q: dict[str, Any] = {"id": f"u{idx}", "base": base, "antecedent": ant, "consequent": con}
        if rng.random() < 0.45:
            g_set = frozenset(ref.freeze(f) for f in ant)
            d_set = frozenset(ref.freeze(f) for f in con)
            cert = ref.decomposition_cert(g_set, d_set, rng, keeps=1)
            if len(json.dumps(cert)) < 250_000:
                q["cert"] = cert
        if rng.random() < 0.15:
            q["engine"] = rng.choice(["fast", "backtracking", None])
        out.append(_encode_query(q))
    return out


def _gen_weighted_queries(rng: random.Random, thresh_n: int, deg_n: int) -> list[bytes]:
    out: list[bytes] = []
    for idx in range(thresh_n):
        base = _gen_weighted_base(rng)
        ant, con = _gen_sequent(rng, depth=2, width=3)
        q: dict[str, Any] = {
            "id": f"wt{idx}",
            "base": base,
            "antecedent": ant,
            "consequent": con,
            "threshold": _rand_weight(rng),
        }
        if rng.random() < 0.3:
            g_set = frozenset(ref.freeze(f) for f in ant)
            d_set = frozenset(ref.freeze(f) for f in con)
            cert = ref.decomposition_cert(g_set, d_set, rng, keeps=1)
            if len(json.dumps(cert)) < 200_000:
                q["cert"] = cert
        out.append(_encode_query(q))
    for idx in range(deg_n):
        base = _gen_weighted_base(rng)
        ant, con = _gen_sequent(rng, depth=2, width=3)
        q = {"id": f"wd{idx}", "base": base, "antecedent": ant, "consequent": con, "degree": True}
        out.append(_encode_query(q))
    return out


def _adversarial_raw(rng: random.Random, idx: int, kind: int) -> bytes:
    if kind == 0:
        return (
            b'{"id":1,"base":{"consequences":[]},'
            b'"antecedent":[{"atom":"p","atom":"q"}],"consequent":[]}'
        )
    if kind == 1:
        return (
            b'{"id":1,"base":{"consequences":[]},'
            b'"antecedent":[{"atom":"p","\\u0061tom":"q"}],"consequent":[]}'
        )
    if kind in (2, 3):
        esc = "\\uD800" if kind == 2 else "\\uDC80"
        return (
            f'{{"id":{idx},"base":{{"consequences":[]}},'
            f'"antecedent":[{{"atom":"{esc}"}}],"consequent":[]}}'
        ).encode()
    if kind == 4:
        exp = rng.randint(100, 999)
        return (
            f'{{"id":1e{exp},"base":{{"consequences":[]}},"antecedent":[],"consequent":[]}}'
        ).encode()
    if kind == 5:
        big = "1" * rng.randint(101, 130)
        return (
            f'{{"id":{big},"base":{{"consequences":[]}},"antecedent":[],"consequent":[]}}'
        ).encode()
    if kind == 6:
        d = rng.randint(258, 270)
        return b'{"id":1,"a":' + b"[" * d + b"]" * d + b"}"
    if kind == 7:
        return b'{"id":1,"base":' + b"\xff" + b"}"
    return b'{"id":1,"base":{"consequences":[]},}'


def _mk_q(qid: Any, base: dict[str, Any], ant: list, con: list, **extra: Any) -> dict[str, Any]:
    return {"id": qid, "base": base, "antecedent": ant, "consequent": con, **extra}


def _adversarial_semantic(rng: random.Random, idx: int, kind: int) -> bytes:
    p, q = {"atom": "p"}, {"atom": "q"}
    ok_b = {"language": ["p", "q"], "consequences": [{"antecedent": ["p"], "consequent": ["q"]}]}
    w_entry = {"antecedent": ["p"], "consequent": ["q"], "weight": "1/2"}
    bad_w = rng.choice(["3/2", "1/0", "1" * 41, 0.5, "1/2/3"])
    dup_b = {
        "consequences": [
            {"antecedent": ["p", "p"], "consequent": ["q"]},
            {"antecedent": ["p"], "consequent": ["q"]},
        ]
    }
    bad_rob = {
        "consequences": [
            {
                "antecedent": ["p"],
                "consequent": ["q"],
                "robustness": {"kind": "monotone", "unless": {"antecedent": ["r"]}},
            }
        ]
    }
    bad_pair = {
        "consequences": [
            {
                "antecedent": ["p"],
                "consequent": ["q"],
                "robustness": {
                    "kind": "guarded",
                    "unless": {"pairs": [{"antecedent": [], "consequent": []}]},
                },
            }
        ]
    }
    bad_wb = {"consequences": [{"antecedent": ["p"], "consequent": ["q"], "weight": bad_w}]}
    wb = {"consequences": [w_entry]}
    table = [
        _mk_q(idx, {"language": ["p"]}, [p], [q]),
        _mk_q(idx, dup_b, [p], [q]),
        _mk_q(idx, bad_rob, [p], [q]),
        _mk_q(idx, bad_pair, [p], [q]),
        _mk_q(idx, ok_b, [{"atom": "p", "neg": q}], [q]),
        _mk_q(idx, ok_b, [p], [q], cert={"ax": True, "keep": False}),
        _mk_q(idx, ok_b, [p], [q], cert={"side": "L", "principal": p, "premises": []}),
        _mk_q(idx, bad_wb, [p], [q], degree=True),
        _mk_q(idx, wb, [p], [q], threshold="1/2", degree=True),
        _mk_q(idx, wb, [p], [q]),
        _mk_q(idx, ok_b, [p], [q], engine="bogus"),
    ]
    return _encode_query(table[kind - 9])


def _gen_adversarial_queries(rng: random.Random, count: int) -> list[bytes]:
    out: list[bytes] = []
    for i in range(count):
        kind = i % 20
        if kind < 9:
            out.append(_adversarial_raw(rng, i, kind))
        else:
            out.append(_adversarial_semantic(rng, i, kind))
    return out


class TestCNmmsDifferential(unittest.TestCase):
    lib: Any = None

    @classmethod
    def setUpClass(cls) -> None:
        if not LEAN_EXE.is_file():
            raise AssertionError(f"nmms-lean binary required at {LEAN_EXE}")
        lib_path = _build_libnmms()
        cls.lib = nmms_c.load_libnmms(lib_path)

    def _assert_matches_lean(self, queries: list[dict[str, Any] | bytes | str]) -> list[dict]:
        raw = [_encode_query(q) for q in queries]
        lean_outs = _run_lean_raw_lines(raw)
        c_outs = [nmms_c.eval_json(r, lib=self.lib) for r in raw]
        diffs = []
        for idx, (c_out, l_out) in enumerate(zip(c_outs, lean_outs)):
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
            _mk_q("deg-tie", w_base, [p], [{"conj": [q, r]}], degree=True),
            _mk_q("deg-zero", w_base, [r], [s], degree=True),
            _mk_q("deg-none", w_base, [q], [p], degree=True),
            _mk_q("w40-hi", w40_base, [p], [q], threshold=f"{n40_hi}/{d40}"),
            _mk_q("w40-gt", w40_base, [q], [r], threshold=f"{n40_hi}/{d40}"),
            _mk_q("w40-eq", w40_base, [q], [r], threshold=f"{n40_lo}/{d40}"),
            _mk_q("w40-deg", w40_base, [p], [q], degree=True),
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
        lean_outs = _run_lean_raw_lines([_encode_query(good_req), _encode_query(bad_hash_req)])
        batch_bytes = b"\n" + _encode_query(good_req) + b"\r\n  \n" + _encode_query(bad_hash_req)
        c_outs = nmms_c.eval_batch_jsonl(batch_bytes, lib=self.lib)
        self.assertEqual(len(c_outs), 2)
        for c_o, l_o in zip(c_outs, lean_outs):
            self.assertEqual(c_o["accepted"], l_o["accepted"])
            self.assertEqual(c_o["in_closure"], l_o["in_closure"])
            self.assertEqual(c_o["request_hash"], l_o["request_hash"])

    def test_5000_randomized_differential_queries(self) -> None:
        rng = random.Random(20261222)
        queries = (
            _gen_unweighted_queries(rng, 2000)
            + _gen_weighted_queries(rng, 1200, 1200)
            + _gen_adversarial_queries(rng, 800)
        )
        self.assertGreaterEqual(len(queries), 5000)
        lean_outs = _run_lean_raw_lines(queries, timeout=300.0)
        batch_payload = b"\n".join(queries) + b"\n"
        c_batch = nmms_c.eval_batch_jsonl(batch_payload, lib=self.lib)
        self.assertEqual(len(c_batch), len(queries))
        diffs = []
        for idx, (raw_q, c_out, l_out) in enumerate(zip(queries, c_batch, lean_outs)):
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
        sample = _gen_unweighted_queries(rng, 200)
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
