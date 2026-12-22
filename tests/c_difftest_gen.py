"""Query generators for differential testing of C99 libnmms vs nmms-lean."""

from __future__ import annotations

import ctypes
import hashlib
import json
import random
from typing import Any

import nmms_reference as ref

ATOMS = ["p", "q", "r", "s"]


class CStr(ctypes.Structure):
    _fields_ = [("data", ctypes.c_char_p), ("len", ctypes.c_size_t)]


class CFormula(ctypes.Structure):
    _fields_ = [
        ("kind", ctypes.c_int),
        ("atom", CStr),
        ("left", ctypes.c_void_p),
        ("right", ctypes.c_void_p),
    ]


class CBase(ctypes.Structure):
    _fields_ = [("entries", ctypes.c_void_p), ("len", ctypes.c_size_t)]


class CSequent(ctypes.Structure):
    _fields_ = [
        ("ant", ctypes.c_void_p),
        ("ant_len", ctypes.c_size_t),
        ("con", ctypes.c_void_p),
        ("con_len", ctypes.c_size_t),
    ]


class CEvalOut(ctypes.Structure):
    _fields_ = [
        ("derivable", ctypes.c_bool),
        ("refute_ok", ctypes.c_bool),
        ("refute_len", ctypes.c_size_t),
    ]


def encode_query(q: dict[str, Any] | bytes | str) -> bytes:
    if isinstance(q, bytes):
        return q
    if isinstance(q, str):
        return q.encode("utf-8")
    return json.dumps(q, separators=(",", ":")).encode("utf-8")


def mk_q(qid: Any, base: dict[str, Any], ant: list, con: list, **extra: Any) -> dict[str, Any]:
    return {"id": qid, "base": base, "antecedent": ant, "consequent": con, **extra}


def rand_weight(rng: random.Random) -> str:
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


def gen_weighted_base(rng: random.Random) -> dict[str, Any]:
    base = ref.gen_base(rng, ATOMS, max_entries=5)
    for entry in base["consequences"]:
        entry["weight"] = rand_weight(rng)
    return base


def gen_sequent(rng: random.Random, depth: int = 3, width: int = 3) -> tuple[list, list]:
    ant = [ref.gen_formula(rng, ATOMS, rng.randint(0, depth)) for _ in range(rng.randint(0, width))]
    con = [ref.gen_formula(rng, ATOMS, rng.randint(0, depth)) for _ in range(rng.randint(0, width))]
    lant = ant + [f for f in ant if rng.random() < 0.25]
    lcon = con + [f for f in con if rng.random() < 0.25]
    rng.shuffle(lant)
    rng.shuffle(lcon)
    return lant, lcon


def gen_unweighted_queries(rng: random.Random, count: int) -> list[bytes]:
    out: list[bytes] = []
    for idx in range(count):
        base = ref.gen_base(rng, ATOMS, max_entries=5)
        if rng.random() < 0.35:
            base = ref.with_containment(base)
        if rng.random() < 0.15 and base["consequences"]:
            entry = base["consequences"][0]
            if entry["robustness"]["kind"] == "guarded":
                entry["robustness"]["unless"]["antecedent"].append("outside_atom")
        ant, con = gen_sequent(rng)
        q: dict[str, Any] = {"id": f"u{idx}", "base": base, "antecedent": ant, "consequent": con}
        if rng.random() < 0.45:
            g_set = frozenset(ref.freeze(f) for f in ant)
            d_set = frozenset(ref.freeze(f) for f in con)
            cert = ref.decomposition_cert(g_set, d_set, rng, keeps=1)
            if len(json.dumps(cert)) < 250_000:
                q["cert"] = cert
        if rng.random() < 0.15:
            q["engine"] = rng.choice(["fast", "backtracking", None])
        out.append(encode_query(q))
    return out


def gen_weighted_queries(rng: random.Random, thresh_n: int, deg_n: int) -> list[bytes]:
    out: list[bytes] = []
    for idx in range(thresh_n):
        base = gen_weighted_base(rng)
        ant, con = gen_sequent(rng, depth=2, width=3)
        q: dict[str, Any] = {
            "id": f"wt{idx}",
            "base": base,
            "antecedent": ant,
            "consequent": con,
            "threshold": rand_weight(rng),
        }
        if rng.random() < 0.3:
            g_set = frozenset(ref.freeze(f) for f in ant)
            d_set = frozenset(ref.freeze(f) for f in con)
            cert = ref.decomposition_cert(g_set, d_set, rng, keeps=1)
            if len(json.dumps(cert)) < 200_000:
                q["cert"] = cert
        out.append(encode_query(q))
    for idx in range(deg_n):
        base = gen_weighted_base(rng)
        ant, con = gen_sequent(rng, depth=2, width=3)
        q = {"id": f"wd{idx}", "base": base, "antecedent": ant, "consequent": con, "degree": True}
        out.append(encode_query(q))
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
        mk_q(idx, {"language": ["p"]}, [p], [q]),
        mk_q(idx, dup_b, [p], [q]),
        mk_q(idx, bad_rob, [p], [q]),
        mk_q(idx, bad_pair, [p], [q]),
        mk_q(idx, ok_b, [{"atom": "p", "neg": q}], [q]),
        mk_q(idx, ok_b, [p], [q], cert={"ax": True, "keep": False}),
        mk_q(idx, ok_b, [p], [q], cert={"side": "L", "principal": p, "premises": []}),
        mk_q(idx, bad_wb, [p], [q], degree=True),
        mk_q(idx, wb, [p], [q], threshold="1/2", degree=True),
        mk_q(idx, wb, [p], [q]),
        mk_q(idx, ok_b, [p], [q], engine="bogus"),
    ]
    return encode_query(table[kind - 9])


def gen_adversarial_queries(rng: random.Random, count: int) -> list[bytes]:
    out: list[bytes] = []
    for i in range(count):
        kind = i % 20
        if kind < 9:
            out.append(_adversarial_raw(rng, i, kind))
        else:
            out.append(_adversarial_semantic(rng, i, kind))
    return out


def make_20k_disj_query() -> bytes:
    ant = [{"disj": [{"atom": f"x{i}"}, {"atom": "p" if i % 2 else "q"}]} for i in range(20000)]
    return encode_query(
        {"id": "disj20k", "base": {"consequences": []}, "antecedent": ant, "consequent": []}
    )


def make_degree_blowup_query() -> bytes:
    n_entries = 200
    entries = [
        {
            "antecedent": [],
            "consequent": [f"c{i}"],
            "robustness": "monotone",
            "weight": f"{n_entries - i}/{n_entries}",
        }
        for i in range(n_entries)
    ]
    ant = [{"disj": [{"atom": f"p{i}"}, {"atom": f"q{i}"}]} for i in range(12)]
    con = [{"atom": f"c{i}"} for i in range(n_entries)]
    return encode_query(
        {
            "id": "deg-blowup",
            "base": {"consequences": entries},
            "antecedent": ant,
            "consequent": con,
            "degree": True,
        }
    )


def make_closure_work_limit_query() -> bytes:
    entries = [{"antecedent": [f"x{i}"], "consequent": [f"y{i}"]} for i in range(3000)]
    closure = [f"c{i}" for i in range(7500)]
    bound = {
        "op": "closure",
        "base": {"consequences": entries},
        "initial_premises": [],
        "claim": {"atom": "z"},
    }
    canon = json.dumps(bound, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    req_hash = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return encode_query(
        {
            **bound,
            "id": "cl-work-limit",
            "request_hash": req_hash,
            "certificate": {"kind": "closure-refutation", "steps": [], "closure": closure},
        }
    )


def make_fast_pairs_budget_query() -> bytes:
    pairs = [{"antecedent": ["z"], "consequent": ["z"]} for _ in range(2000)]
    entry = {
        "antecedent": [],
        "consequent": [],
        "robustness": {"kind": "guarded", "unless": {"pairs": pairs}},
    }
    ant = [{"disj": [{"atom": f"p{i}"}, {"atom": f"q{i}"}]} for i in range(10)]
    return encode_query(
        {
            "id": "fast-pairs-limit",
            "base": {"consequences": [entry]},
            "antecedent": ant,
            "consequent": [],
        }
    )


def make_cut_compile_budget_query() -> bytes:
    ant30 = [f"a{k}" for k in range(30)]
    triples: list[list[str]] = []
    for x in range(30, 60):
        for y in range(x + 1, 60):
            for z in range(y + 1, 60):
                triples.append([f"a{x}", f"a{y}", f"a{z}"])
                if len(triples) == 600:
                    break
            if len(triples) == 600:
                break
        if len(triples) == 600:
            break
    entries = [
        {"antecedent": ant30, "consequent": triples[i], "weight": f"{601 - i}/601"}
        for i in range(600)
    ]
    entries.append({"antecedent": ["a0"], "consequent": ["a0"], "weight": "1/601"})
    return encode_query(
        {
            "id": "cut-compile-limit",
            "base": {"consequences": entries},
            "antecedent": [{"atom": "a0"}],
            "consequent": [{"atom": "a0"}],
            "degree": True,
        }
    )
