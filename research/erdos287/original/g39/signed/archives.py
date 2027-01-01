"""Acquire pinned public archives. This script never executes downloaded code."""
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent
checks = {b:a for a,b in (line.split() for line in (here / "archives.sha256").read_text().splitlines())}
pins = json.loads((here / "tools/pinned.json").read_text())
archives = {"lean-4.35.0-linux.tar.zst": "https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst"}
for name, (repo, rev) in pins.items():
    if not (re.fullmatch("[a-zA-Z0-9_-]+", name) and re.fullmatch("[a-zA-Z0-9_-]+/[a-zA-Z0-9_-]+", repo) and re.fullmatch("[a-f0-9]{40}", rev)):
        raise ValueError(name)
    archives[name + ".tar.gz"] = "https://codeload.github.com/" + repo + "/tar.gz/" + rev
if archives.keys() != checks.keys():
    raise ValueError("Unpinned archive")
for name, url in archives.items():
    dest = pathlib.Path(name)
    if len(sys.argv) == 2:
        shutil.copyfile(pathlib.Path(sys.argv[1]) / "setup" / name, dest)
    else:
        subprocess.run(["curl", "-fsSL", "--proto", "=https", "--connect-timeout", "15", "--retry", "3", url, "-o", name], check=True)
    with dest.open("rb") as fd:
        if hashlib.file_digest(fd, "sha256").hexdigest() != checks[name]:
            raise ValueError(name)
    print("Verified", name)
