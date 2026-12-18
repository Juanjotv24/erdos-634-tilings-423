from replay import evidence

import gzip
import json
from itertools import product
from pathlib import Path
from math import gcd
from functools import cmp_to_key, cache

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE")

from fractions import Fraction

S = 1


@cache
def Z(k):
    if k == 3:
        return (1, 0)
    if k == 4:
        return (0, 1)
    d = 1 if k < 3 else -1
    return tuple(Fraction(u, 4) - v for u, v in zip(Z(k + d), Z(k + 2 * d)))


def subtract(q, p):
    return q[0] - p[0], q[1] - p[1]


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def add(p, v):
    return p[0] + v[0], p[1] + v[1]


def scale(t, v):
    return t * v[0], t * v[1]


def edges(V):
    return [(p, subtract(V[(i + 1) % 3], p)) for i, p in enumerate(V)]


O = (0, 0)
ray = scale(-1, Z(6))


def inside(p):
    return p[1] >= 0 and det(p, ray) >= 0


def norma2(p):
    x, y = p
    return x * x + y * y + Fraction(x * y, 4)


def legal(t):
    return (
        t >= 0
        and int(t) == t
        and any((t - 15 * j) % 4 == 0 for j in range(int(t) // 15 + 1))
    )


@cache
def shape(h, j, s):
    K = (j, j + 1, j + 3) if h else (j, j + 2, j + 3)
    V = tuple(scale(s * l, Z(k)) for k, l in zip(K, (4, 15, 16) if h else (16, 15, 4)))
    assert add(add(*V[:2]), V[2]) == (0, 0) and det(*V[:2]) > 0
    return K, V


def filter_boundary(code, ln):
    v = code + ln

    @cache
    def pos(q):
        if not inside(q):
            return None
        a = {}
        if q[1] == 0:
            t = q[0]
            if not (
                legal(t) and t <= code and legal(code - t) or t >= v and legal(t - v)
            ):
                return None
            a[0] = t
        if det(q, ray) == 0:
            t = Fraction(q[1], ray[1])
            if not legal(t):
                return None
            a[1] = t
        return a

    def allowed(U):
        f = [pos(p) for p in U]
        if None in f:
            return False
        for a, b in zip(f, f[1:] + f[:1]):
            if 0 in a and 0 in b:
                x, y = sorted((a[0], b[0]))
                if not (y <= code or x >= v or (x, y) == (code, v)):
                    return False
        return True

    return allowed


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


def geometry(kind, D, meta, C, code):
    assert type(D) is int and D > 0 and meta[:2] == [None, None]
    ln = {"a0": 4, "b1": 15}[kind]
    allowed = filter_boundary(code, ln)
    tiles = {1: ()}
    signatures = {1: {(O, 3, -1), (O, 6, 1)}}
    for n, (h, j, s, (x, y)) in enumerate(meta[2:], 2):
        assert all(type(u) is int for u in (x, y, h, j, s))
        assert h in (0, 1) and s in (-1, 1)
        p = (Fraction(x, D), Fraction(y, D))
        K, V = shape(h, j, s)
        T = p, add(p, V[0]), subtract(p, V[2])
        assert all(inside(p) for p in T)
        tiles[n] = T
        signatures[n] = incidences(T, K)
    radius = max(norma2(p) for n in tiles for p in tiles[n])
    assert radius < 69**2
    assert len({frozenset(v) for v in tiles.values()}) == len(tiles)

    @cache
    def candidates(p, k, s):
        out = set()
        for h, j, sign in product((0, 1), range(k - 3, k + 1), (-1, 1)):
            K, V = shape(h, j, sign)
            if k not in K:
                continue
            i = K.index(k)
            if s == -1:
                i = (i + 1) % 3
            U = (p, add(p, V[i]), subtract(p, V[i - 1]))
            if allowed(U):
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

    L = (code, 0)
    R = (code + ln, 0)
    possible = set()
    for U in candidates(L, 3, 1):
        if R not in U:
            continue
        (P,) = U - {L, R}

        if norma2(subtract(P, L)) == (225 if kind == "a0" else 16):
            possible.add(U)
    assert 0 < len(possible) <= (2 if kind == "a" else 1)
    for row in C:
        assert all(type(x) is int and abs(x) in tiles for x in row)
        if row == [1]:
            continue
        pos = [x for x in row if x > 0]
        neg = [-x for x in row if x < 0]
        if not neg and code is not None:
            choices = {frozenset(tiles[i]) for i in pos}
            assert possible <= choices
        elif len(neg) == 2:
            i, j = neg
            assert not pos and 1 < i < len(meta) and 1 < j < len(meta) and i != j
            assert overlap(tiles[i], tiles[j])
        else:
            assert len(neg) == 1 and 1 not in pos and implies(neg[0], pos), row
    return radius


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


def load(kind, t):
    path = evidence / (f"cbetaA9{kind}_{t}.cert.gz")
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.load(f)


def checks():
    r = 0
    n = 0
    for t in (16, 20, 24, 28, 32, 36, 40, 44, 47, 48):
        for kind in ("b1", "a0"):
            D, m, C, P = load(kind, t)
            r = max(r, geometry(kind, D, m, C, t))
            logic(C, P, len(m))
            print(
                "OK",
                kind,
                t,
                len(m) - 2,
                len(C),
                len(P),
                "running maximum radius",
                float(r) ** 0.5,
                flush=True,
            )
            n += 1
    print("Total", n, "radius^2 maximum", r, "approximate radius", float(r) ** 0.5)


if __name__ == "__main__":
    checks()
