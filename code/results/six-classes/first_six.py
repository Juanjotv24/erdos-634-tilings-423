from replay import evidence

import gzip
import json
from itertools import product
from pathlib import Path
from math import gcd
from functools import cmp_to_key, cache

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")


S = 4096
Z = {3: (S, 0), 4: (0, S)}
for i in [*range(5, 10), *range(2, -4, -1)]:
    s = 1 if i < 3 else -1
    Z[i] = tuple(x // 4 - y for x, y in zip(Z[i + s], Z[i + 2 * s]))
    assert all(4 * (u + w) == v for u, v, w in zip(Z[i], Z[i + s], Z[i + 2 * s]))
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
    for i in mask:
        j, h = divmod(i, 2)
        K = (j, j + 1, j + 3) if h else (j, j + 2, j + 3)
        L = (4, 15, 16) if h else (16, 15, 4)
        for sign in (1, -1):
            V = tuple(scale(sign * l, Z[k]) for k, l in zip(K, L))
            assert add(add(*V[:2]), V[2]) == (0, 0) and det(*V[:2]) > 0
            yield (h, j, sign), (K, V)


def vertices(formas):
    from heapq import heappop, heappush
    from functools import reduce

    def admite(steps):
        g = reduce(gcd, steps)
        P = {w // g for w in steps if w}
        m = min(P)
        ending = [(0, 0)]
        dist = {0: 0}
        while ending:
            d, r = heappop(ending)
            if d != dist[r]:
                continue
            for w in P:
                j = (r + w) % m
                if j not in dist or d + w < dist[j]:
                    dist[j] = d + w
                    heappush(ending, (d + w, j))
        return lambda u: u >= 0 and u % g == 0 and u // g >= dist[(u // g) % m]

    tests = []
    vectores = {v for _, V in formas.values() for v in V}
    for k in {i for K, _ in formas.values() for i in K}:
        vals = [det(Z[k], p) for p in B]
        tests.append(
            (Z[k], min(vals), max(vals), admite({abs(det(Z[k], v)) for v in vectores}))
        )
    bordes = []
    for p, k, d in zip(B, (3, 0, 6), (141, 192, 192)):
        ok = admite({v for v in [4, 15, 16] if scale(v, Z[k]) in vectores})
        bordes.append(
            (
                p,
                Z[k],
                {add(p, scale(i, Z[k])) for i in range(d + 1) if ok(i) and ok(d - i)},
            )
        )

    @cache
    def valido(p):
        if not inside(p):
            return False
        for a, v, L in bordes:
            if not det(v, subtract(p, a)) and p not in L:
                return False
        for v, m, M, t in tests:
            h = det(v, p)
            if not t(h - m) or not t(M - h):
                return False
        return True

    return valido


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
        assert all(inside(q) for q in T)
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
            if all(A(q) for q in U):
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
    return True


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
    import classes as c

    pairs = [(0, 1), (6, 7), (0, -1), (4, 3), (8, 7), (2, 5), (6, 1), (0, -5), (12, 7)]
    sets = {frozenset(t) for t in product(*pairs)}
    assert min(map(len, sets)) == 5
    R = {s for s in sets if len(s) == 6}
    for s in sets:
        if len(s) == 5:
            R.update(s | {i} for i in range(-6, 14) if i not in s)

    def connected(s):
        D = {0}
        for _ in range(6):
            for i in s:
                if D.intersection(c.dirs(i)):
                    D.update(c.dirs(i))
        return all(set(c.dirs(i)) <= D for i in s)

    R = {s for s in R if connected(s)}
    assert len(R) == 114
    C = c.cases()
    assert len(C) == 57
    assert {frozenset(s) for s in C} | {frozenset(7 - i for i in s) for s in C} == R
    assert {c.name(s) for s in C} == set(
        (evidence / ("orbits.txt")).read_text(encoding="utf-8-sig").splitlines()
    )
    return C


if __name__ == "__main__":
    import classes as c
    from collections import Counter

    cnt = Counter()
    left = []
    for n, m in enumerate(sets_to_check(), 1):
        path = evidence / (f"cs{n}.cert.gz")
        if c.private(m):
            result = "private " + c.private(m)
        elif c.solve(m) == "frac":
            result = "fractional"
        elif path.exists():
            with gzip.open(path, "rt", encoding="utf-8") as f:
                D, meta, C, proof = json.load(f)
            geometry(m, D, meta, C)
            logic(C, proof, len(meta))
            result = f"RUP {len(meta)-2} tiles {len(C)} clauses {len(proof)} steps"
        else:
            left.append(n)
            result = "unresolved"
        print(n, c.name(m), result, flush=True)
        cnt[result.split()[0]] += 1
    assert cnt == {"private": 29, "fractional": 6, "RUP": 14, "unresolved": 8}
    assert left == [4, 12, 34, 41, 42, 50, 51, 53]
    print(dict(cnt))
