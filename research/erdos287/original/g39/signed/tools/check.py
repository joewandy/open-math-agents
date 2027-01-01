"""Verify original input files against the working tree in the read-only sandbox."""
import hashlib
import json
import os
from pathlib import Path

def trees(p):
    for root, directories, files in os.walk(p):
        directories[:] = [d for d in directories if d not in {".lake", ".git"}]
        for name in sorted(files):
            file = Path(root, name)
            if file.suffix == ".lean" or name in {"lake-manifest.json", "lakefile.toml", "lean-toolchain"}:
                yield file.relative_to(p).as_posix(), hashlib.sha256(file.read_bytes()).hexdigest()

src = Path("/sources")
work = Path("/work/root")
for name in sorted(json.loads(Path("/tools/pinned.json").read_text())):
    orig = dict(trees(src / name))
    rebuilt = dict(trees(work if name == "erdos" else work / ".lake/packages" / name))
    if not orig or orig != rebuilt:
        raise ValueError((name, "source integrity", sorted(set(orig.items()) ^ set(rebuilt.items()))[:2]))
    digest = hashlib.sha256(json.dumps(orig, sort_keys=True).encode()).hexdigest()
    print("Original inputs match", name, len(orig), digest)
