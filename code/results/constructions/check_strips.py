import json
from pathlib import Path
from collections import Counter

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


def check(obj, m):
    s = obj["scale"]
    assert type(s) == int and s > 0
    O = (0, 0)
    b, a, n = (47 * m, 0), (16 * m, 60 * m), 47 * m * m

    def pt(x, y):
        return s * x, s * y

    B, A = pt(*b), pt(*a)
    R = O, B, A
    assert len(obj["tiles"]) == (381 if m == 3 else n)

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
    assert add * n == det(*R) * len(tris)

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
    if m != 3:
        word(B, A)
    if m in (16, 17, 18, 19):
        import sector_controls

        sector_controls.mutations()
        sector_controls.check(m, word, O, B, A)
    if m in (3, 16, 17, 18, 19):
        q = m % 16
        assert base == [(4, "beta")] * 4 + [(15, "alpha")] * q + [(16, "alpha")] * (
            (47 * m - 16 - 15 * q) // 16
        )
        assert base[4][1] == "alpha" and sum(l == 15 for l, _ in base) == q
        assert leg[:4] == [(16, "beta")] * 4
        print(
            "T",
            m,
            "tiles",
            len(tris),
            "base",
            Counter(l for l, _ in base),
            "fifth",
            base[4],
            flush=True,
        )
    else:
        print("T", m, "OK", len(tris), flush=True)
    return {frozenset(t) for t in tris}


def crop(complete, obj):
    s = obj["scale"]
    assert s == 16
    rec = check(obj, 3)

    def fits(t):
        return all(
            y >= 0 and 180 * x >= 48 * y and 180 * x + 93 * y <= 180 * 141 * s
            for x, y in t
        )

    assert rec == {t for t in complete if fits(t)}

    B, A = (141, 0), (48, 180)
    assert 63 * det((0, 0), B, A) ** 2 > 16 * d4(A, B) * 131**2
    P = (61 * s, 0)

    def x(i, j):
        return (P[0] + 256 * i + 225 * j, 60 * j)

    block = set()
    for i in range(5):
        for j in range(5 - i):
            block.add(frozenset((x(i, j), x(i + 1, j), x(i, j + 1))))
            if i + j < 4:
                block.add(frozenset((x(i + 1, j), x(i, j + 1), x(i + 1, j + 1))))
    assert len(block) == 25 and block <= rec
    Q = x(0, 5)
    J = (121 * s, 16 * s)
    assert 180 * Q[0] + 93 * Q[1] == 180 * 141 * s
    assert 75 * (J[0] - P[0]) == 64 * (Q[0] - P[0]) and 75 * J[1] == 64 * Q[1]
    assert d4(P, J) == 4 * (s * 64) ** 2 and d4(J, Q) == 4 * (s * 11) ** 2

    for i in range(4):
        x0, y0 = (61 + 15 * i) * s, 4 * i * s
        assert frozenset(((x0, y0), (x0, y0 + 4 * s), (x0 + 15 * s, y0 + 4 * s))) in rec
    K = (106 * s, 12 * s)
    assert frozenset((K, (106 * s, 16 * s), J)) in rec
    assert (
        det(P, Q, K) == 0
        and d4(P, K) == 4 * (s * 48) ** 2
        and det(P, Q, (106 * s, 16 * s)) > 0
    )
    assert not any(
        4 * a + 15 * b + 16 * c == 11
        for a in range(3)
        for b in range(2)
        for c in range(2)
    )
    print(
        "T3 crop verified including radius 115, base, left leg, H(5) and impossible remainder 11."
    )
