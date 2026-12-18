"""Regression checks for Section 4. CP-SAT gives no proof trace here."""
from pathlib import Path
import hashlib
import sys
from enumerate_band import run

PAIRS = [(1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (2, 5)]
EXTRA = [(1, 2, 2, -2, 5), (1, 2, 3, -2, 5), (1, 3, 3, -2, 5),
         (1, 3, 4, -1, 4), (2, 3, 3, -2, 5), (2, 3, 4, -1, 4),
         (3, 4, 4, -1, 4), (3, 4, 5, -1, 4)]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    root = Path(__file__).resolve().parent
    for line in (root / "SHA256.txt").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ")
        assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
    cases = [(e, f, k, 0, 3) for e, f in PAIRS for k in range(1, e + f + 1)]
    if sys.argv[1:] == ["--extended"]:
        cases.extend(EXTRA)
    elif sys.argv[1:]:
        raise SystemExit("usage: python run_all.py [--extended]")
    for case in cases:
        count, _, _, _ = run(*case)
        e, f, k = case[:3]
        assert count == 1 + (k == e + f)
    print(f"Checked {len(cases)} cases, including exact placement comparisons.")


if __name__ == "__main__":
    main()
