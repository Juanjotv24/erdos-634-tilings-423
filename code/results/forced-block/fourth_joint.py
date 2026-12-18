from rup import logic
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


def norm_squared(p):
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


def mirrored_grid():
    def point(i, j):
        y = 15 * j
        return (141 - 4 * (i + j) - Fraction(y, 4), y)

    for i in range(4):
        for j in range(4 - i):
            yield point(i, j), point(i + 1, j), point(i, j + 1)
            if i + j < 3:
                yield point(i + 1, j), point(i, j + 1), point(i + 1, j + 1)


B = ((0, 0), (141, 0), (48, 180))


def inside(p):
    x, y = p
    return y >= 0 and 180 * x + 93 * y <= 180 * 141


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


def geometry(D, meta, C):
    assert type(D) is int and D > 0 and meta[:2] == [None, None]

    def allowed(U):
        if not all(map(inside, U)):
            return False
        for n, k, total in [(0, 3, 141), (1, 0, 192)]:
            arc = {}
            for q in U:
                d = subtract(q, B[n])
                if det(d, Z(k)) == 0:
                    t = Fraction(d[0], Z(k)[0])
                    if k == 0 and not legal(t) or k == 3 and not legal(141 - t):
                        return False
                    if k == 0 and (t < 64 and t % 16 or t >= 64 and not legal(t - 64)):
                        return False
                    if k == 3 and t >= 109 and t not in [109, 125, 129, 133, 137, 141]:
                        return False
                    arc[q] = t
            for p, q in zip(U, U[1:] + U[:1]):
                if (
                    p in arc
                    and q in arc
                    and k == 0
                    and arc[p] < 64
                    and arc[q] - arc[p] != 16
                ):
                    return False
        return True

    tiles = {1: B}
    signatures = {1: {(B[1], 0, -1), (B[1], 3, 1)}}
    for n, (h, j, s, (x, y)) in enumerate(meta[2:], 2):
        assert all(type(u) is int for u in (x, y, h, j, s))
        assert h in (0, 1) and s in (-1, 1)

        p = (Fraction(x, D), Fraction(y, D))
        K, V = shape(h, j, s)
        T = p, add(p, V[0]), subtract(p, V[2])
        assert all(inside(p) for p in T)
        tiles[n] = T
        signatures[n] = incidences(T, K)

    radius = max(
        norm_squared(subtract(B[1], q)) for i in tiles if i != 1 for q in tiles[i]
    )
    assert radius < 69**2
    print("radius^2", radius)
    assert len({frozenset(v) for v in tiles.values()}) == len(tiles)

    @cache
    def candidates(p, k, s, orient=0):
        out = set()
        for h, j, sign in product((0, 1), range(k - 3, k + 1), (-1, 1)):
            if orient and sign != orient:
                continue
            K, V = shape(h, j, sign)
            if k not in K:
                continue
            i = K.index(k)
            if s == -1:
                i = (i + 1) % 3
            U = (p, add(p, V[i]), subtract(p, V[i - 1]))
            if allowed(U) and not any(
                overlap(U, tuple_ccw(X)) for X in fixed_tiles if X != frozenset(U)
            ):
                out.add(frozenset(U))
        return out

    def implies(n, positive):
        for p, k, s in signatures[n]:
            if (p, k, -s) in signatures[1]:
                continue
            if not all((p, k, -s) in signatures[m] for m in positive):
                continue
            covered = {frozenset(tiles[m]) for m in positive}
            missing = candidates(p, k, -s) - covered
            if not missing or (
                n != 1 and all(overlap(tiles[n], tuple_ccw(u)) for u in missing)
            ):
                return True
        return False

    def double_response(i, j, positive):
        for p, k, s in signatures[i] & signatures[j]:
            if (p, k, -s) in signatures[1]:
                continue
            if not all((p, k, -s) in signatures[v] for v in positive):
                continue
            covered = {frozenset(tiles[t]) for t in positive}
            for d in (-1, 1):
                missing = candidates(p, k, -s, d) - covered
                if all(
                    any(overlap(tiles[n], tuple_ccw(u)) for n in (i, j))
                    for u in missing
                ):
                    return True
        return False

    double = 0
    L = (125, 0)

    def f(j):
        return add(L, scale(4 * j, Z(0)))

    fixed_tiles = {
        frozenset((f(j), f(j + 1), subtract(f(j), (16, 0)))) for j in range(4)
    }
    assert len(fixed_tiles) == 4
    fixed_tiles.update(frozenset(t) for t in mirrored_grid())

    aux = frozenset((L, add(L, scale(-16, Z(2))), add(L, scale(15, Z(0)))))
    fixed_tiles.add(aux)

    def clashes(n):
        return any(
            overlap(tiles[n], tuple_ccw(u))
            for u in fixed_tiles
            if u != frozenset(tiles[n])
        )

    def following(n, pos):
        for t in range(4, 60, 4):
            q = add(L, scale(-t, Z(2)))
            if (q, 2, -1) not in signatures[n]:
                continue
            if not any(add(q, scale(a, Z(2))) in tiles[n] for a in (4, 16) if a <= t):
                continue
            res = {
                U
                for U in candidates(q, 2, 1)
                if any(add(q, scale(-a, Z(2))) in U for a in (4, 16) if t + a <= 60)
            }
            if res <= {frozenset(tiles[i]) for i in pos}:
                return True
        return False

    for row in C:
        assert all(type(x) is int and abs(x) in tiles for x in row)
        if row == [1]:
            continue
        pos = [x for x in row if x > 0]
        neg = [-x for x in row if x < 0]
        if not neg:
            assert fixed_tiles & {frozenset(tiles[i]) for i in pos}, row
        elif len(neg) == 2:
            i, j = neg
            assert 1 < i < len(meta) and 1 < j < len(meta) and i != j and 1 not in pos
            if pos or not overlap(tiles[i], tiles[j]):
                assert double_response(i, j, pos), row
                double += 1
        else:
            assert len(neg) == 1 and 1 not in pos
            if not pos and clashes(neg[0]):
                continue
            assert implies(neg[0], pos) or following(neg[0], pos), row
    return None, double


def tuple_ccw(u):
    p, q, r = u
    return (p, q, r) if det(subtract(q, p), subtract(r, p)) > 0 else (p, r, q)


def main():
    with gzip.open((evidence / "censayo61.cert.gz"), "rt") as f:
        D, M, C, P = json.load(f)
    _, double = geometry(D, M, C)
    logic(C, P, len(M))
    print("OK", len(M) - 2, len(C), len(P), double)


if __name__ == "__main__":
    main()
