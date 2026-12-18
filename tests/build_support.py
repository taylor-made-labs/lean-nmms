"""Prepare the Lean artifacts required by the Python acceptance tests."""
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
_built = False


def lake_command():
    """Find Lake, including elan's standard installation outside PATH."""
    lake = shutil.which("lake")
    if lake:
        return lake
    elan_lake = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "bin" / "lake"
    if elan_lake.is_file():
        return str(elan_lake)
    raise FileNotFoundError("Lake not found; install elan and the toolchain in lean-toolchain")


def ensure_build(require_lake=False):
    """Build once per test process; Lake checks whether artifacts are current."""
    global _built
    if _built or (os.environ.get("NMMS_LEAN_EXE") and not require_lake):
        return
    timeout = float(os.environ.get("NMMS_BUILD_TIMEOUT", "600"))
    try:
        subprocess.run([lake_command(), "build"], cwd=ROOT, check=True, timeout=timeout)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
        raise RuntimeError("lake build failed or timed out; see output above") from exc
    _built = True
