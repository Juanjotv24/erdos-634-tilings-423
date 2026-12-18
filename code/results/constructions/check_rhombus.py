import json
from pathlib import Path
from collections import Counter
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")


def det(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def d4(p, q):
    x, y = p[0] - q[0], p[1] - q[1]
    return 4 * x * x + x * y + 4 * y * y


def sides(t):
    return zip(t, t[1:] + t[:1])


def disjoint(T, U):
    for A, B in ((T, U), (U, T)):
        for p, q in sides(A):
            if all(det(p, q, r) <= 0 for r in B):
                return True
    return False


def check(obj, kind):
    s = obj["scale"]
    assert type(s) == int and s > 0
    O = (0, 0)
    b, a, n = {
        "Delta32": ((128, 0), (128, 480), 1024),
        "T8": ((376, 0), (128, 480), 3008),
        "T4": ((188, 0), (64, 240), 752),
    }[kind]

    def pt(x, y):
        return s * x, s * y

    B, A = pt(*b), pt(*a)
    R = O, B, A
    assert len(obj["tiles"]) == n

    assert 63 * det(*R) ** 2 > 16 * d4(A, B) * s * s * 100**2
    assert d4(O, B) > 4 * (100 * s) ** 2 and d4(O, A) > 4 * (100 * s) ** 2
    L = {4 * (s * k) ** 2: k for k in (4, 15, 16)}
    tris = []
    boxes = []
    add = 0
    for raw in obj["tiles"]:
        assert len(raw) == 3 and all(
            len(p) == 2 and all(type(z) == int for z in p) for p in raw
        )
        i, j, k = map(tuple, raw)
        t = (i, j, k) if det(i, j, k) > 0 else (i, k, j)
        assert sorted(d4(p, q) for p, q in sides(t)) == sorted(L)
        assert all(det(p, q, v) >= 0 for p, q in sides(R) for v in t)
        add += det(*t)
        x, y = zip(*t)
        boxes.append((min(x), max(x), min(y), max(y), len(tris)))
        tris.append(t)
    assert add == det(*R)

    active = []
    for x, X, y, Y, i in sorted(boxes):
        active = [a for a in active if a[0] > x]
        for _, z, Z, j in active:
            if z < Y and y < Z:
                assert disjoint(tris[i], tris[j]), (i, j)
        active.append((X, y, Y, i))

    def word(u, v):
        parts = []
        for t in tris:
            for a, b in sides(t):
                if det(u, v, a) or det(u, v, b):
                    continue
                if d4(u, a) > d4(u, b):
                    a, b = b, a
                (c,) = set(t) - {a, b}
                parts.append((d4(u, a), a, b, c))
        p = u
        w = []
        for _, a, b, c in sorted(parts):
            assert p == a
            w.append((L[d4(a, b)], {4: "alpha", 15: "beta", 16: "gamma"}[L[d4(b, c)]]))
            p = b
        assert p == v
        return w

    base = word(O, B)
    leg = word(O, A)
    word(B, A)
    assert base[:4] == [(4, "beta")] * 4
    if kind == "T4":
        return
    assert base[4:8] == [(15, "alpha")] * 4
    assert leg[:4] == [(16, "beta")] * 4
    S = {frozenset(t) for t in tris}
    assert frozenset((pt(16, 0), pt(31, 0), pt(31, 4))) in S

    count = 0
    for j in range(4):
        for i in range(4 - j):
            x = 4 * (i + j)
            y = 15 * j
            p, q, r, h = pt(x, y), pt(x + 4, y), pt(x + 4, y + 15), pt(x + 8, y + 15)
            assert frozenset((p, q, r)) in S
            count += 1
            if i + j < 3:
                assert frozenset((q, r, h)) in S
                count += 1
    assert count == 16
    cuts = {-1: [], 1: []}
    for t in tris:
        for a, b in sides(t):
            if a[0] != 16 * s or b[0] != 16 * s:
                continue
            y, Y = sorted((a[1], b[1]))
            if Y <= 0 or y >= 60 * s:
                continue
            (c,) = set(t) - {a, b}
            cuts[1 if c[0] > 16 * s else -1].append((y, Y))
    for sign, step in [(-1, 15), (1, 4)]:
        assert sorted(cuts[sign]) == [
            (i * s, (i + step) * s) for i in range(0, 60, step)
        ]
    print(
        kind,
        "OK",
        n,
        "tiles. Radius 100 covered. Grid of 16 tiles. Opposite partitions of 60 verified.",
    )
    print("Base from beta", base[:8])
    return S
