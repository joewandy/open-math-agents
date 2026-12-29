"""Reproduce the four public arithmetic audits and the 354-term control.

Run under Python 3.12 as an ordinary user. Only the standard library is used.
"""
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1] / 'evidence'


def verify(script, output):
    source = HERE / script
    expected = HERE / output
    data = subprocess.check_output([sys.executable, "-IB", source], cwd=source.parent)
    if data != expected.read_bytes():
        raise SystemExit(f"Output changed for {script}. Compare it with {output}.")
    print(f"PASS {output}", flush=True)


if __name__ == "__main__":
    if not __debug__ or os.getuid() == 0:
        raise SystemExit("Run without -O and as a non-root user.")
    for src, dst in [
        ("g24/audit.py", "g24/audit.txt"),
        ("g24/contact/chain_check.py", "g24/contact/chain_audit.txt"),
        ("g24/cuts/audit.py", "g24/cuts/audit.txt"),
        ("g25/find.py", "g25/control.json"),
        ("g25/complete.py", "g25/list.txt"),
        ("g25/audit.py", "g25/audit.txt"),
    ]:
        verify(src, dst)
