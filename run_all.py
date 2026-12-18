"""Verify the nine standard-library evidence groups in this review draft."""
import argparse
from pathlib import Path
import subprocess
import sys

GROUPS = ("apex-corners", "constructions", "five-classes", "six-classes", "prior-checks", "forced-block", "origin-61", "crossing-words", "start-44")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="Write derived CSV tables")
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    import hashlib
    for line in (base / "SHA256.txt").read_text(encoding="ascii").splitlines():
        key, path = line.split("  ", 1)
        if hashlib.sha256((base/path).read_bytes()).hexdigest() != key:
            raise ValueError(f"Hash mismatch for {path}")
    for name in GROUPS:
        print(f"\nChecking {name}", flush=True)
        cmd = [sys.executable, "-I", "-S", str(base / "code/results" / name / "run_all.py")]
        if args.export and name in ("crossing-words","start-44"):
            cmd.append("--export")
        subprocess.run(cmd, check=True, cwd=base)
    subprocess.run([sys.executable, "-I", "-S", str(base / "code/common/recover_rup.py")], check=True)
    print("All nine evidence groups and the secondary RUP replay passed.")


if __name__ == "__main__":
    main()
