import gzip
from replay import evidence
import json, sys, math
from pathlib import Path
from collections import defaultdict


def boundary_segments(t):
    lines = defaultdict(lambda: defaultdict(int))
    for tr in t:
        for p, q in zip(tr, tr[1:] + tr[:1]):
            x, y = q[0] - p[0], q[1] - p[1]
            g = math.gcd(x, y)
            if (x, y) < (0, 0):
                g = -g
            x //= g
            y //= g
            l = lines[x, y, x * p[1] - y * p[0]]
            l[tuple(p)] += 1
            l[tuple(q)] -= 1
    for (x, y, h), L in lines.items():
        n = 0
        for p in sorted(L):
            if n:
                yield (prev, p) if n > 0 else (p, prev)
            n += L[p]
            prev = p
            assert -1 <= n <= 1
        assert n == 0


def interior(a, b, s):
    return not (
        a[1] == b[1] == 0
        or all(180 * x + 93 * y == 141 * 180 * s for x, y in (a, b))
        or all(180 * x == 48 * y for x, y in (a, b))
    )


from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O")
root = evidence


def det(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def sides(t):
    return zip(t, t[1:] + t[:1])


def disjoint(a, b):
    return any(
        all(det(p, q, r) <= 0 for r in v)
        for u, v in ((a, b), (b, a))
        for p, q in sides(u)
    )


def d(p, q):
    x, y = p[0] - q[0], p[1] - q[1]
    return 4 * x * x + x * y + 4 * y * y


def verify_patch(obj, ending, t):
    s = obj["scale"]
    assert s == 256

    def p(x, y):
        return s * x, s * y

    O, B, A = p(0, 0), p(141, 0), p(48, 180)
    U = p(61, 0)
    V = p(125, 0)
    P = p(F(469, 4), 15)
    Q = p(F(2101, 16), F(75, 4))
    R = p(F(533, 4), 15)
    target = O, B, A
    placed = []
    base = []
    bank = []
    leg = []
    ls = {4 * (s * k) ** 2: k for k in (4, 15, 16)}
    for raw in obj["tiles"]:
        assert all(type(u) == int for a in raw for u in a)
        i, j, k = map(tuple, raw)
        tr = (i, j, k) if det(i, j, k) > 0 else (i, k, j)
        assert sorted(d(u, v) for u, v in sides(tr)) == sorted(ls)
        assert all(det(a, b, w) >= 0 for w in tr for a, b in sides(target))
        assert det(*tr) == 60 * s * s
        assert all(disjoint(tr, other) for other in placed)
        placed.append(tr)
        for a, b in sides(tr):
            if a[1] == b[1] == 0:
                (z,) = set(tr) - {a, b}
                base.append((a[0] // s, ls[d(a, b)], ls[d(b, z)]))
            if det(U, Q, a) == det(U, Q, b) == 0 and a < b and U <= a < Q:
                bank.append((F(4 * a[1], s), F(4 * b[1], s)))
            if det(B, A, a) == det(B, A, b) == 0:
                leg.append((F(16 * a[1], 15 * s), F(16 * b[1], 15 * s)))
    exp = (
        [(4, 15)] * 4
        + [(15, 4)] * 3
        + [(16, 4)] * 4
        + ([(16, 4)] if ending == "c" else [(4, 16)] * 4)
    )
    assert [(l, a) for x, l, a in sorted(base)] == exp
    assert sum(l for l, a in exp) == 141
    S = {frozenset(tr) for tr in placed}
    from geometry import fixed, D

    required = [[(F(x, D), F(y, D)) for x, y in a.v] for a in fixed(ending, False)]
    assert all(frozenset(p(F(x), F(y)) for x, y in raw) in S for raw in required)
    if t:
        assert frozenset((P, Q, R)) in S
    spans = {
        0: [16, 16, 16, 4, 4, 4],
        20: [16, 4, 15, 16, 16, 4, 4],
        24: [16, 4, 4, 15, 16, 16, 4],
    }[t]
    assert sorted(bank) == [
        (sum(spans[:i]), sum(spans[: i + 1])) for i in range(len(spans))
    ]
    assert len(placed) == {0: 235, 20: 110, 24: 104}[t]
    uncovered = [(a, b) for a, b in boundary_segments(placed) if interior(a, b, s)]
    level = min(min(a[1], b[1]) for a, b in uncovered)
    if not t:
        assert all(z[1] <= 60 * s for tr in placed for z in tr)
        assert all(a[1] == b[1] == 60 * s for a, b in uncovered)
        assert len(placed) * 60 == (141 + 94) * 60
    else:
        assert level > 19 * s
    L = 0
    for a, b in sorted(leg):
        if a != L:
            break
        L = b
    assert L >= (35 if t else 64)
    print(ending, t, len(S), "level", F(level, s), "leg", L, "seam", spans)
    return S


def main():
    for t, name in [(0, "endpoint"), (20, "crossing20"), (24, "crossing24")]:
        a, c = [
            verify_patch(
                json.loads(
                    gzip.decompress((root / (name + "_" + r + ".json.gz")).read_bytes())
                ),
                r,
                t,
            )
            for r in "ac"
        ]
        assert len(a - c) == len(c - a) == 8
        for tr in (a - c) | (c - a):
            for x, y in tr:
                assert (
                    0 <= y <= 15 * 256
                    and 180 * 125 * 256 <= 180 * x + 93 * y <= 180 * 141 * 256
                )
    for j in range(1, 4):
        v = (125 * 256 - 496 * j, 960 * j)
        x = (v[0] - 1024, v[1] + 4096)
        w = (v[0] - 1860, v[1] + 3600)
        assert [d(a, b) for a, b in ((v, x), (v, w), (x, w))] == [
            4 * (k * 256) ** 2 for k in (16, 15, 4)
        ]
        assert v[1] < 15 * 256 < w[1]
    print("Exchange and shifted positions verified")


if __name__ == "__main__":
    main()
