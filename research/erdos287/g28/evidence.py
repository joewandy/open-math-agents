"""Regenerate the ten recorded outputs and require byte-for-byte agreement."""

from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TESTS = (
    ("a/survey.py", "a/survey.jsonl"),
    ("a/dual.py", "a/checked.txt"),
    ("a/scales.py", "a/scales.txt"),
    ("a/generate.py", "proof/G28Census.lean"),
    ("b/propagate.py", "b/checked.txt"),
    ("c/contacts.py", "c/checked.txt"),
    ("d/challenge.py", "d/checked.txt"),
    ("d/audit.py", "d/audit.txt"),
    ("d/finite.py", "d/finite.txt"),
    ("background/threshold/pairs.py", "background/threshold/pairs.txt"),
)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    for program, record in TESTS:
        output = subprocess.check_output([sys.executable, "-IB", str(HERE / program)])
        if output != (HERE / record).read_bytes():
            raise SystemExit(f"Output of {program} differs from {record}")
        print(f"Matched {record}", flush=True)
    print(f"PASS G28: {len(TESTS)} arithmetic checks")


if __name__ == "__main__":
    main()
