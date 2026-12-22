"""Zero-dependency Python ctypes wrapper for in-process libnmms (C99)."""

from __future__ import annotations

import ctypes
import json
import os
import threading
from collections.abc import Iterable
from pathlib import Path
from typing import Any

_DEFAULT_LIB: ctypes.CDLL | None = None
_DEFAULT_LIB_LOCK = threading.Lock()


def _default_lib_path() -> Path:
    env = os.environ.get("NMMS_LIB_PATH")
    if env:
        return Path(env)
    c_dir = Path(__file__).resolve().parent.parent
    for name in ("libnmms.so", "libnmms.dylib", "nmms.dll"):
        candidate = c_dir / name
        if candidate.is_file():
            return candidate
    return c_dir / "libnmms.so"


def _configure_abi(lib: ctypes.CDLL) -> ctypes.CDLL:
    lib.nmms_eval_json.argtypes = [ctypes.c_char_p, ctypes.c_size_t]
    lib.nmms_eval_json.restype = ctypes.c_void_p
    lib.nmms_eval_batch_jsonl.argtypes = [ctypes.c_char_p, ctypes.c_size_t]
    lib.nmms_eval_batch_jsonl.restype = ctypes.c_void_p
    lib.nmms_free.argtypes = [ctypes.c_void_p]
    lib.nmms_free.restype = None
    lib.nmms_version.argtypes = []
    lib.nmms_version.restype = ctypes.c_char_p
    return lib


def load_libnmms(lib_path: str | Path | None = None) -> ctypes.CDLL:
    """Load libnmms shared library and bind its C99 ABI signatures."""
    global _DEFAULT_LIB
    if lib_path is None:
        with _DEFAULT_LIB_LOCK:
            if _DEFAULT_LIB is None:
                _DEFAULT_LIB = _configure_abi(ctypes.CDLL(str(_default_lib_path())))
            return _DEFAULT_LIB
    return _configure_abi(ctypes.CDLL(str(Path(lib_path))))


def version(lib: ctypes.CDLL | None = None) -> str:
    """Return the loaded libnmms version string."""
    cdll = lib if lib is not None else load_libnmms()
    raw = cdll.nmms_version()
    return raw.decode("utf-8") if raw is not None else ""


def _to_bytes(payload: dict[str, Any] | str | bytes) -> bytes:
    if isinstance(payload, bytes):
        return payload
    if isinstance(payload, str):
        return payload.encode("utf-8")
    return json.dumps(payload, separators=(",", ":")).encode("utf-8")


def eval_json_raw(query: dict[str, Any] | str | bytes, lib: ctypes.CDLL | None = None) -> str:
    """Evaluate one NMMS query in-process and return the raw JSON result string."""
    cdll = lib if lib is not None else load_libnmms()
    raw = _to_bytes(query)
    ptr = cdll.nmms_eval_json(raw, len(raw))
    if not ptr:
        raise MemoryError("nmms_eval_json returned NULL")
    try:
        return ctypes.string_at(ptr).decode("utf-8")
    finally:
        cdll.nmms_free(ptr)


def eval_json(
    query: dict[str, Any] | str | bytes, lib: ctypes.CDLL | None = None
) -> dict[str, Any]:
    """Evaluate one NMMS query in-process and return the parsed JSON response dict."""
    return json.loads(eval_json_raw(query, lib=lib))


def eval_batch_jsonl_raw(
    jsonl: Iterable[dict[str, Any]] | str | bytes,
    lib: ctypes.CDLL | None = None,
) -> str:
    """Evaluate a newline-delimited batch of NMMS queries in one C call."""
    cdll = lib if lib is not None else load_libnmms()
    if isinstance(jsonl, bytes):
        raw = jsonl
    elif isinstance(jsonl, str):
        raw = jsonl.encode("utf-8")
    else:
        lines = [json.dumps(q, separators=(",", ":")) for q in jsonl]
        raw = ("\n".join(lines) + ("\n" if lines else "")).encode("utf-8")
    ptr = cdll.nmms_eval_batch_jsonl(raw, len(raw))
    if not ptr:
        raise MemoryError("nmms_eval_batch_jsonl returned NULL")
    try:
        return ctypes.string_at(ptr).decode("utf-8")
    finally:
        cdll.nmms_free(ptr)


def eval_batch_jsonl(
    jsonl: Iterable[dict[str, Any]] | str | bytes,
    lib: ctypes.CDLL | None = None,
) -> list[dict[str, Any]]:
    """Evaluate a JSONL batch in-process and return the parsed JSON response dicts."""
    text = eval_batch_jsonl_raw(jsonl, lib=lib)
    return [json.loads(line) for line in text.split("\n") if line]
