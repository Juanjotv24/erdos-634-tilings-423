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


def inside(p):
    return all(
        det(subtract(B[(i + 1) % 3], a), subtract(p, a)) >= 0 for i, a in enumerate(B)
    )


def target(mode):
    global B, indices, sides
    if mode == "la":
        indices = (3, 0, -3)
        sides = (192, 141, 192)
    elif mode == "lb":
        indices = (3, 9, 6)
        sides = (192, 192, 141)
    else:
        assert mode == "base"
        indices = (3, 0, 6)
        sides = (141, 192, 192)
    B = ((0, 0), (sides[0], 0), scale(-sides[2], Z(indices[2])))
    assert add(B[1], scale(sides[1], Z(indices[1]))) == B[2] and det(B[1], B[2]) > 0
    for i, p in enumerate(B):
        x, y = subtract(p, B[i - 2])
        assert x * x + y * y + Fraction(x * y, 4) == sides[i] ** 2


@cache
def shape(h, j, s):
    K = (j, j + 1, j + 3) if h else (j, j + 2, j + 3)
    V = tuple(scale(s * l, Z(k)) for k, l in zip(K, (4, 15, 16) if h else (16, 15, 4)))
    assert add(add(*V[:2]), V[2]) == (0, 0) and det(*V[:2]) > 0
    return K, V


def filter_boundary(hip, code=0):
    tables = []
    for p, k, d in zip(B, indices, sides):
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
        if k == 3:
            u = code
            v = code + 64
            if d == 192:
                paths = [
                    (x, y) for x in range(3) for y in range(9) if 4 * x + 15 * y == u
                ]
                assert len(paths) == 1
                x, y = paths[0]
                pa = set(range(u, v + 1, 16))
                ar = {(t, t + 16) for t in range(u, v, 16)}
                for start, X, Y in ((0, x, y), (v, 2 - x, 8 - y)):
                    for i in range(X + 1):
                        for j in range(Y + 1):
                            t = start + 4 * i + 15 * j
                            pa.add(t)
                            if i < X:
                                ar.add((t, t + 4))
                            if j < Y:
                                ar.add((t, t + 15))
                pts &= pa
                edges &= ar
            else:

                def legal(n):
                    return n >= 0 and any(
                        (n - 15 * i) % 4 == 0 for i in range(n // 15 + 1)
                    )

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


def geometry(mask, D, meta, C, code=0, corner=None):
    assert type(D) is int and D > 0 and meta[:2] == [None, None]
    allowed = filter_boundary(mask, code)
    tiles = {1: B}
    signatures = {1: {(p, k, -s) for p, k, s in incidences(B, indices)}}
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
    if code is not None:
        u = code
        width, height = 4, 4

        def x(i, j):
            return add((u + 16 * i, 0), scale(-15 * j, Z(1)))

        for j in range(height):
            for i in range(width - j):
                required.add(frozenset([x(i, j), x(i + 1, j), x(i, j + 1)]))
                if i + 1 < width - j:
                    required.add(frozenset([x(i + 1, j), x(i + 1, j + 1), x(i, j + 1)]))
        if corner:
            assert sides[0] == 141 and corner in ("L", "R")
            if corner == "L":
                required.add(frozenset([(0, 0), (16, 0), scale(-4, Z(6))]))
            else:
                required.add(
                    frozenset([(141, 0), (125, 0), add((141, 0), scale(4, Z(0)))])
                )

        for U in candidates(x(0, 0), 1, 1):
            if any(add(x(0, 0), scale(-l, Z(1))) in U for l in (4, 16)):
                bank.add(U)
    for row in C:
        assert all(type(x) is int and abs(x) in tiles for x in row)
        if row == [1]:
            continue
        pos = [x for x in row if x > 0]
        neg = [-x for x in row if x < 0]
        if not neg and code is not None:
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


def check(filename, hip, code=0, corner=None):
    path = evidence / (filename + ".cert.gz")
    with gzip.open(path, "rt", encoding="utf-8") as f:
        D, meta, C, P = json.load(f)
    geometry(hip, D, meta, C, code, corner)
    logic(C, P, len(meta))
    print("OK", filename, len(meta) - 2, len(C), len(P), flush=True)


def checks():
    target("base")
    base = {3: [(8, 3, 4), (4, 3, 5), (0, 3, 6)]}
    for u in (12, 27, 42, 57):
        check("cizq" + str(u), base, u)
    for u in (20, 35, 50):
        check("cder" + str(u), base, u)
    print("7 additional origins excluded")
    for u in (16, 31, 46, 61):
        check("cesL" + str(u), base, u, "L")
        if u != 61:
            check("cesR" + str(u), base, u, "R")
    print("7 conditional corner exclusions")
