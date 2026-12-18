"""Recover a unit-conflict order from unordered clause supports.

This secondary check deliberately forgets the order in each supplied hint
list. It trusts neither the given order nor any recorded unit assignment.
Use the result-specific runners first to establish the geometric premises.
"""
from collections import defaultdict
import argparse
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def recover(formula, lemma, support):
    # A dict maps each variable to its assigned truth value.
    values = {}
    for lit in lemma:
        if lit == 0 or (abs(lit) in values and values[abs(lit)] != (lit < 0)):
            raise ValueError("Invalid assumption")
        values[abs(lit)] = lit < 0
    inverse = defaultdict(list)
    residual = {}
    ready = []
    order = []
    for index in sorted(set(support), reverse=True):
        if type(index) is not int or not 0 <= index < len(formula):
            raise ValueError("Reference outside prefix")
        left = set()
        for lit in formula[index]:
            if abs(lit) not in values:
                left.add(lit)
            elif values[abs(lit)] == (lit > 0):
                break
        else:
            residual[index] = left
            for lit in left:
                inverse[lit].append(index)
            if len(left) <= 1:
                ready.append(index)
    while ready:
        i = ready.pop()
        if i not in residual:
            continue
        row = residual.pop(i)
        order.append(i)
        if not row:
            return order
        lit, = row
        for satisfied in inverse[lit]:
            residual.pop(satisfied, None)
        for affected in inverse[-lit]:
            if affected in residual:
                residual[affected].remove(-lit)
                if len(residual[affected]) <= 1:
                    ready.append(affected)
    raise ValueError("No conflict by unit propagation")


def replay(path, export):
    with gzip.open(path, "rt", encoding="utf8") as source:
        scale, tiles, initial, proof = json.load(source)
    db = list(initial)
    recovered = []
    for lemma, support in proof:
        order = recover(db, lemma, support)
        recovered.append([lemma, order])
        db.append(lemma)
    if not recovered or recovered[-1][0]:
        raise ValueError("No empty clause")
    if export:
        out = ROOT / "generated" / "rup" / path.parent.name
        out.mkdir(parents=True, exist_ok=True)
        payload = json.dumps([scale, tiles, initial, recovered], separators=(",", ":"))
        (out / path.name).write_bytes(gzip.compress(payload.encode(), mtime=0))
    return len(proof), sum(row != original for row, original in zip(recovered, proof))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="Save regenerated traces")
    args = parser.parse_args()
    for db, lemma, support in [([[1], [2]], [], [0, 1]), ([[1]], [], [-1]), ([[1]], [], [1])]:
        try:
            recover(db, lemma, support)
        except ValueError:
            continue
        raise RuntimeError("Bad support accepted")
    for group, count in [("apex-corners", 100), ("five-classes", 4),
                         ("six-classes", 32), ("forced-block", 48)]:
        files = sorted((ROOT / "certificates" / group).glob("*.gz"))
        if len(files) != count:
            raise ValueError(group)
        totals = [replay(f, args.export) for f in files]
        print(group, count, "files,", sum(n for n, _ in totals),
              "steps,", sum(m for _, m in totals), "changed orders", flush=True)


if __name__ == "__main__":
    main()
