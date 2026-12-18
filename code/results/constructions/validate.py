import sys, json
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")


def dif(p, q):
    return p[0] - q[0], p[1] - q[1]


def det(a, b, c):
    x, y = dif(b, a)
    u, v = dif(c, a)
    return x * v - y * u


def dist4(a, b):
    x, y = dif(b, a)
    return 4 * x * x + x * y + 4 * y * y


def ccw(t):
    a, b, c = t
    return (a, b, c) if det(a, b, c) > 0 else (a, c, b)


def edges(t):
    return zip(t, t[1:] + t[:1])


def disjoint(t, u):
    return any(
        all(det(p, q, r) <= 0 for r in b)
        for a, b in [(t, u), (u, t)]
        for p, q in edges(a)
    )


def box(t):
    x, y = zip(*t)
    return min(x), min(y), max(x), max(y)


def test(obj):
    s = obj["scale"]
    assert type(s) == int and s > 0
    O = (0, 0)
    B = (188 * s, 0)
    A = (64 * s, 240 * s)
    target = O, B, A
    assert len(obj["tiles"]) == 752
    tris = []
    for tile in obj["tiles"]:
        assert len(tile) == 3 and all(
            len(p) == 2 and all(type(x) == int for x in p) for p in tile
        )
        t = ccw(tuple(map(tuple, tile)))
        assert sorted(dist4(p, q) for p, q in edges(t)) == [
            4 * s * s * d * d for d in (4, 15, 16)
        ]
        assert all(det(a, b, p) >= 0 for a, b in edges(target) for p in t)
        tris.append(t)
    assert sum(det(*t) for t in tris) == det(*target)
    boxes = list(map(box, tris))
    for i, j in combinations(range(len(tris)), 2):
        x, y, X, Y = boxes[i]
        a, b, U, V = boxes[j]
        if x < U and a < X and y < V and b < Y:
            assert disjoint(tris[i], tris[j]), (i, j)

    def word(o, e):
        parts = []
        for t in tris:
            for a, b in edges(t):
                if det(o, e, a) or det(o, e, b):
                    continue
                if dist4(o, a) > dist4(o, b):
                    a, b = b, a
                (c,) = set(t) - {a, b}
                parts.append((dist4(o, a), a, b, c))
        p = o
        w = ""
        for _, a, b, c in sorted(parts):
            assert p == a
            p = b

            def letra(x, y):
                return {4 * s * s * l * l: k for k, l in zip("abc", (4, 15, 16))}[
                    dist4(x, y)
                ]

            w += letra(a, b) + letra(b, c).upper().replace("C", "G") + " "
        assert p == e
        return w.split()

    for e in [O, B]:
        w = word(A, e)
        assert all(x in ("bA", "cA") for x in w[:4])
        if len(set(w[:4])) == 2:
            assert w[4] in ("bA", "cA")
        b = c = 0
        for item in w:
            if max(b, c) >= 4:
                break
            assert item in ("bA", "cA")
            b += int(item == "bA")
            c += int(item == "cA")
        assert max(b, c) == 4
        if w[:4] == ["bA"] * 4:
            assert w[4] != "bG"
    for o, e in [(O, B), (B, O), (O, A), (B, A)]:
        w = word(o, e)
        d = 0
        eje = dif(e, o)
        otro = next(x for x in target if x not in (o, e))
        v = dif(otro, o)

        def local(a, b):
            from fractions import Fraction as F

            return tuple(
                x
                + F(a * i, 188 if e != A else 256)
                + F(b * j, 188 if otro != A else 256)
                for x, i, j in zip(o, eje, v)
            )

        for i in range(1, 4):
            if w[: i + 1] != ["aB"] * (i + 1):
                break
            t = {local(4 * i, 0), local(4 * i - 4, 16), local(4 * i, 16)}
            assert any(set(tile) == t for tile in tris)
        for x in w:
            if d <= 50:
                assert x[1] != "G"
            if d in [4, 8, 12]:
                assert x not in ("bA", "cA")
            d += {"a": 4, "b": 15, "c": 16}[x[0]]
    return tuple(" ".join(word(A, e)[:6]) for e in (O, B))
