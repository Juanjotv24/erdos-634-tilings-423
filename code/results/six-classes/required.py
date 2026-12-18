from fractions import Fraction as F
import json
from itertools import combinations
from apex import Z, add, scale, norma2, subtract, tuple_ccw, overlap, det


def espejo(p):
    x, y = p
    return (141 - x - F(y, 4), y)


def base(u, ending):
    f = []

    def insert_tile(a, b, c, flip=False):
        V = (a, b, c)
        if flip:
            V = tuple(map(espejo, V))
        f.append(tuple_ccw(V))

    def x(i, j):
        return add((u + 16 * i, 0), scale(-15 * j, Z(1)))

    for j in range(4):
        for i in range(4 - j):
            insert_tile(x(i, j), x(i + 1, j), x(i, j + 1))
            if i + j < 3:
                insert_tile(x(i + 1, j), x(i, j + 1), x(i + 1, j + 1))

    def corner(m, q, flip):
        for i in range(0, m * 4, 4):
            insert_tile((i, 0), (i + 4, 0), (i + 4, 15), flip)
            if i:
                insert_tile((i, 0), (i, 15), (i + 4, 15), flip)
        for j in range(q):
            t = 4 * m + 15 * j

            insert_tile((t, 0), (t + 15, 0), add((t, 0), scale(-16, Z(1))), flip)

    if u <= 61:
        q = (u - 16) // 15
        corner(4, q, False)
        if ending == "c":
            insert_tile((0, 0), (16, 0), (1, F(15, 4)), True)
        else:
            corner(4, 3 - q, True)
    elif u < 77:
        corner((77 - u) // 4, 0, True)

    B = ((0, 0), (141, 0), (48, 180))
    for V in f:
        assert sorted(norma2(subtract(p, q)) for p, q in combinations(V, 2)) == [
            16,
            225,
            256,
        ]
        for p in V:
            for a, b in zip(B, B[1:] + B[:1]):
                assert det(subtract(b, a), subtract(p, a)) >= 0
    assert not any(overlap(a, b) for a, b in combinations(f, 2))
    return f
