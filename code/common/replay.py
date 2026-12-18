"""Integrity checks and optional export of derived review tables."""

import hashlib
from pathlib import Path
import sys

project = Path(__file__).resolve().parents[2]
result = Path(sys.argv[0]).resolve().parent
evidence = project / "certificates" / result.name


def verify_manifest(folder):
    for line in (folder / "SHA256.txt").read_text(encoding="ascii").splitlines():
        expected, path = line.split("  ", 1)
        if hashlib.sha256((folder / path).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Checksum mismatch: {path}")


def start():
    if not __debug__:
        raise RuntimeError("Run without -O")
    if sys.argv[1:] not in ([], ["--export"]):
        raise SystemExit("usage: python run_all.py [--export]")
    for folder in (result, evidence):
        verify_manifest(folder)


def report(name, data):
    print(name, len(data.splitlines()) - 1, "rows", hashlib.sha256(data).hexdigest())
    if "--export" in sys.argv:
        folder = project / "generated" / result.name
        folder.mkdir(exist_ok=True, parents=True)
        (folder / name).write_bytes(data)
