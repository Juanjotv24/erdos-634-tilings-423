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
    scale(t, Z(k)) for k, t in [(3, 141), (0, 192), (6, 192)]
]


@cache
def shape(h, j, s):
    K = (j, j + 1, j + 3) if h else (j, j + 2, j + 3)
    V = tuple(scale(s * l, Z(k)) for k, l in zip(K, (4, 15, 16) if h else (16, 15, 4)))
    assert add(add(*V[:2]), V[2]) == (0, 0) and det(*V[:2]) > 0
    return K, V


def filter_boundary(hip, code=0):
    tables = []
    for p, k, d in zip(B, (3, 0, 6), (141, 192, 192)):
        pts, edges = set(), set()
        for z in range(1, 1 + d // 16):
            for y in range(1 + d // 15):
                x = (d - 15 * y - 16 * z) // 4
                if x < 0 or 4 * x + 15 * y + 16 * z != d:
                    continue
                if k in hip and (x, y, z) not in hip[k]:
                    continue
                for a, b, c in product(range(x + 1), range(y + 1), range(z + 1)):
                    t = 4 * a + 15 * b + 16 * c
                    pts.add(t)
                    for w, n in [(4, x - a), (15, y - b), (16, z - c)]:
                        if n:
                            edges.add((t, t + w))
        if code and k == 3:
            u = code % 100
            v = u + (80 if code >= 100 else 64)

            def legal(n):
                return n >= 0 and any((n - 15 * i) % 4 == 0 for i in range(n // 15 + 1))

            pts = {
                t
                for t in pts
                if (t <= u and legal(t) and legal(u - t))
                or (t >= v and legal(t - v) and legal(141 - t))
                or (u < t < v and (t - u) % 16 == 0)
            }
            edges = {
                (a, b)
                for a, b in edges
                if a in pts
                and b in pts
                and (b <= u or a >= v or (u <= a and b <= v and b - a == 16))
            }
        assert pts
        tables.append((p, Z(k), pts, edges))

    @cache
    def pos(q):
        if not inside(q):
            return None
        a = {}
        for i, (p, v, P, E) in enumerate(tables):
            if det(subtract(q, p), v) == 0:
                u = 0 if v[0] else 1
                t = Fraction(q[u] - p[u], v[u])
                if t not in P:
                    return None
                a[i] = t
        return a

    def allowed(U):
        f = [pos(p) for p in U]
        if None in f:
            return False
        for a, b in zip(f, f[1:] + f[:1]):
            for i in a.keys() & b.keys():
                if (a[i], b[i]) not in tables[i][3]:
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


def geometry(mask, D, meta, C, code=0, swapped=False):
    assert type(D) is int and D > 0 and meta[:2] == [None, None]
    allowed = filter_boundary(mask, code)
    tiles = {1: B}
    signatures = {1: {(p, k, -s) for p, k, s in incidences(B, (3, 0, 6))}}
    for n, (h, j, s, (x, y)) in enumerate(meta[2:], 2):
        assert all(type(u) is int for u in (x, y, h, j, s))
        assert h in (0, 1) and s in (-1, 1)
        p = (Fraction(x, D), Fraction(y, D))
        K, V = shape(h, j, s)
        T = p, add(p, V[0]), subtract(p, V[2])
        assert all(inside(p) for p in T)
        tiles[n] = T
        signatures[n] = incidences(T, K)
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

    required = set()
    bank = set()
    if code:
        u = code % 100
        width, height = (5, 1) if code >= 100 else (4, 4)

        def x(i, j):
            return add((u + 16 * i, 0), scale(-15 * j, Z(1)))

        for j in range(height):
            for i in range(width - j):
                required.add(frozenset([x(i, j), x(i + 1, j), x(i, j + 1)]))
                if i + 1 < width - j:
                    required.add(frozenset([x(i + 1, j), x(i + 1, j + 1), x(i, j + 1)]))
        if swapped:
            assert width == 5
            v = x(0, 1)
            required.add(frozenset([v, add(v, (15, 0)), add(v, scale(-16, Z(1)))]))

        for U in candidates(x(0, 0), 1, 1):
            if any(add(x(0, 0), scale(-l, Z(1))) in U for l in (4, 16)):
                bank.add(U)
    for row in C:
        assert all(type(x) is int and abs(x) in tiles for x in row)
        if row == [1]:
            continue
        pos = [x for x in row if x > 0]
        neg = [-x for x in row if x < 0]
        if not neg and code:
            choices = {frozenset(tiles[i]) for i in pos}
            assert required.intersection(choices) or bank <= choices
        elif len(neg) == 2:
            i, j = neg
            assert not pos and 1 < i < len(meta) and 1 < j < len(meta) and i != j
            assert overlap(tiles[i], tiles[j])
        else:
            assert len(neg) == 1 and 1 not in pos and implies(neg[0], pos), row
    return True


def tuple_ccw(u):
    p, q, r = u
    return (p, q, r) if det(subtract(q, p), subtract(r, p)) > 0 else (p, r, q)


def check(filename, hip, code=0, swapped=False):
    path = evidence / (filename + ".cert.gz")
    with gzip.open(path, "rt", encoding="utf-8") as f:
        D, meta, C, P = json.load(f)
    geometry(hip, D, meta, C, code, swapped)
    logic(C, P, len(meta))
    print("OK", filename, len(meta) - 2, len(C), len(P), flush=True)


def checks():
    bases = {3: [(8, 3, 4), (4, 3, 5), (0, 3, 6)]}
    pending = []
    for t in (0, 100):
        for p in range(1, 9 - t // 25):
            for q in range(4):
                if p == 8 - t // 25 and q < 3:
                    continue
                code = t + 4 * p + 15 * q
                for pref in ["ct", "cp", "cw"]:
                    if (evidence / f"{pref}{code}.cert.gz").exists():
                        check(pref + str(code), bases, code, pref == "cw" and t == 100)
                        break
                else:
                    pending.append(code)
    assert sorted(pending) == [
        12,
        16,
        20,
        27,
        31,
        35,
        42,
        46,
        50,
        57,
        61,
        65,
        69,
        73,
        77,
    ]
    print("Remaining", pending)
