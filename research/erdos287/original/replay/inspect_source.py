"""Check the source archive and pin all object bytes independently of tar metadata."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tarfile


def check_archive(path, expected_count, expected_digest):
    rows = {}
    with tarfile.open(path, "r:") as archive:
        for item in archive:
            p = Path(item.name)
            assert item.isfile() and not p.is_absolute() and ".." not in p.parts
            assert item.name == p.as_posix() and item.name not in rows
            rows[item.name] = sha256(archive.extractfile(item).read()).hexdigest()
    manifest = "".join(f"{rows[name]}  {name}\n" for name in sorted(rows))
    digest = sha256(manifest.encode()).hexdigest()
    print(path.name, len(rows), "members, inventory SHA-256", digest)
    assert len(rows) == expected_count and digest == expected_digest, path.name


if not __debug__:
    raise SystemExit("Run without Python optimization")
upper, lower = map(Path, sys.argv[1:])
here = "g41/formal/analytic"
prior = "g41/formal/tail"
for name in ("inspection", "tools", "base", "sources"):
    subprocess.run(
        ["sha256sum", "--check", "--strict", "--status", f"{here}/{name}.sha256"],
        check=True,
    )
expected = [f"{prior}/{f}" for f in ("sources.sha256", "adapt.py", "inputs.txt")]
expected.extend(
    f"{here}/{f}"
    for f in (
        "verify.py", "G41ClosedReadout.lean", "targets.txt", "externals",
        "additions", "sources.sha256", "upstream.new",
    )
)
extra = [
    line.split("  ", 1)[1]
    for line in Path(here + "/sources.sha256").read_text().splitlines()
]
assert len(extra) == 320
expected.extend(extra)
with tarfile.open(upper / "source.tar", "r:") as t:
    assert t.getnames() == expected
    for item in t:
        path = Path(item.name)
        assert item.isfile() and not path.is_absolute() and ".." not in path.parts
        assert t.extractfile(item).read() == path.read_bytes(), item.name
print("Matched all", len(expected), "archived upper inputs against the checkout")
check_archive(upper / "checked.tar", 772,
              "2a5cc5eab6ecf7087a3a37c8326c7347fabc9dafd520bee73fc02db2d6d1a148")
check_archive(lower / "windows.tar", 1931,
              "5a4fb4296b39c1135f3dc8c920c3a520d3f93b3db35062311b71da978ca8b7cd")
