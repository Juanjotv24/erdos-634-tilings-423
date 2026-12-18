from replay import evidence

import gzip
import json
from itertools import product
from pathlib import Path
from math import gcd
from functools import cmp_to_key, cache

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")


S = 64
Z = [(-31, 60), (-60, -16), (16, -64), (64, 0), (0, 64), (-64, 16), (-16, -60)]
for i in range(5):
    assert all(4 * (u + w) == v for u, v, w in zip(Z[i], Z[i + 1], Z[i + 2]))
B = ((0, 0), (141 * S, 0), (48 * S, 180 * S))


def subtract(q, p):
    return q[0] - p[0], q[1] - p[1]


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def add(p, v):
    return p[0] + v[0], p[1] + v[1]


def scale(t, v):
    return t * v[0], t * v[1]


def inside(p):
    x, y = p
    return y >= 0 and 180 * x >= 48 * y and 180 * x + 93 * y <= 180 * 141 * S


def edges(V):
    return [(p, subtract(V[(i + 1) % 3], p)) for i, p in enumerate(V)]


assert [v for _, v in edges(B)] == [
    scale(t, Z[k]) for k, t in [(3, 141), (0, 192), (6, 192)]
]


def classes(mask):
    for i in range(8):
        if not (mask >> i) & 1:
            continue
        j, h = divmod(i, 2)
        K = (j, j + 1, j + 3) if h else (j, j + 2, j + 3)
        L = (4, 15, 16) if h else (16, 15, 4)
        for sign in (1, -1):
            V = tuple(scale(sign * l, Z[k]) for k, l in zip(K, L))
            assert add(add(*V[:2]), V[2]) == (0, 0) and det(*V[:2]) > 0
            yield (h, j, sign), (K, V)


def vertices(formas):
    steps = {d for _, V in formas.values() for d in V}
    rayos = {(u // gcd(u, v), v // gcd(u, v)) for u, v in steps}

    def compara(p, q):
        if (p[1] < 0) != (q[1] < 0):
            return -1 if p[1] < 0 else 1
        if not p[1] and not q[1]:
            return q[0] - p[0]
        return det(q, p)

    R = sorted(rayos, key=cmp_to_key(compara))
    A = None
    for i, r in enumerate(R):
        h = add(r, R[i - 1])
        assert all(det(h, d) != 0 for d in steps)
        assert all(det(h, d) != 0 for _, d in edges(B))
        step = [d for d in steps if det(h, d) > 0]
        ending = [min(B, key=lambda p: det(h, p))]
        vistos = set(ending)
        for x, y in ending:
            for u, v in step:
                q = (x + u, y + v)
                if q not in vistos and (inside(q) if A is None else q in A):
                    vistos.add(q)
                    ending.append(q)
        A = vistos
    return A


def overlap(V, W):
    for U, X in ((V, W), (W, V)):
        for p, d in edges(U):
            if max(det(d, subtract(q, p)) for q in X) <= 0:
                return False
    return True


def incidences(V, K):
    return {
        (p, k, s) for i, k in enumerate(K) for p, s in ((V[i], 1), (V[(i + 1) % 3], -1))
    }


def geometry(mask, D, meta, C):
    assert type(D) is int and D > 0 and meta[:2] == [None, None]
    formas = dict(classes(mask))
    A = vertices(formas)
    tiles = {1: B}
    signatures = {1: {(p, k, -s) for p, k, s in incidences(B, (3, 0, 6))}}
    for n, (h, j, s, (x, y)) in enumerate(meta[2:], 2):
        assert all(type(u) is int for u in (x, y, h, j, s))
        assert x * S % D == 0 and y * S % D == 0
        p = (x * S // D, y * S // D)
        K, V = formas[h, j, s]
        T = p, add(p, V[0]), subtract(p, V[2])
        assert all(q in A for q in T)
        tiles[n] = T
        signatures[n] = incidences(T, K)
    assert len({frozenset(v) for v in tiles.values()}) == len(tiles)

    @cache
    def candidates(p, k, s):
        out = set()
        for K, V in formas.values():
            if k not in K:
                continue
            i = K.index(k)
            if s == -1:
                i = (i + 1) % 3
            U = (p, add(p, V[i]), subtract(p, V[i - 1]))
            if all(q in A for q in U):
                out.add(frozenset(U))
        return out

    def implies(n, positives):
        for p, k, s in signatures[n]:
            if (p, k, -s) in signatures[1]:
                continue
            if not all((p, k, -s) in signatures[m] for m in positives):
                continue
            covered = {frozenset(tiles[m]) for m in positives}
            missing = candidates(p, k, -s) - covered
            if not missing or (
                n != 1 and all(overlap(tiles[n], tuple_ccw(u)) for u in missing)
            ):
                return True
        return False

    for row in C:
        assert all(type(x) is int and abs(x) in tiles for x in row)
        if row == [1]:
            continue
        pos = [x for x in row if x > 0]
        neg = [-x for x in row if x < 0]
        if len(neg) == 2:
            i, j = neg
            assert not pos and 1 < i < len(meta) and 1 < j < len(meta) and i != j
            assert overlap(tiles[i], tiles[j])
        else:
            assert len(neg) == 1 and 1 not in pos and implies(neg[0], pos), row
    return len(A)


def tuple_ccw(u):
    p, q, r = u
    return (p, q, r) if det(subtract(q, p), subtract(r, p)) > 0 else (p, r, q)


def logic(C, proof, n):
    base = list(C)
    for row, hints in proof:
        assert all(type(x) is int and 0 < abs(x) < n for x in row)
        false_literals = set(row)
        assert not any(-x in false_literals for x in row)
        conflict = False
        for i in hints:
            assert type(i) is int and 0 <= i < len(base) and not conflict
            free = 0
            for v in base[i]:
                if v not in false_literals:
                    if -v in false_literals:
                        break
                    assert not free
                    free = v
            else:
                if free:
                    false_literals.add(-free)
                else:
                    conflict = True
        assert conflict
        base.append(row)
    assert proof and base[-1] == []


def sets_to_check():
    pairs = [(0, 1), (6, 7), (0, -1), (4, 3), (8, 7), (2, 5), (6, 1), (0, -5), (12, 7)]
    sets = {frozenset(t) for t in product(*pairs)}
    assert min(map(len, sets)) == 5
    masks = {sum(1 << j for j in c) for c in sets if len(c) == 5}
    assert len(masks) == 8
    reps = [151, 171, 179, 241]
    assert masks == set(reps) | {int(format(i, "08b")[::-1], 2) for i in reps}
    return reps


if __name__ == "__main__":
    for m in sets_to_check():
        path = evidence / (str(m) + ".cert.gz")
        with gzip.open(path, "rt", encoding="utf-8") as f:
            D, meta, C, proof = json.load(f)
        nv = geometry(m, D, meta, C)
        logic(C, proof, len(meta))
        print(
            f"OK {m}  vertices={nv}  tiles={len(meta)-2}  clauses={len(C)}  RUP_steps={len(proof)}",
            flush=True,
        )
    print("OK 8 masks including reflections. At least six classes required.")
