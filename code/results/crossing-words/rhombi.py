from replay import evidence, report

"""Check replacement geometry against the surviving words."""
from pathlib import Path
import csv
from itertools import combinations
import geometry as v


def check_tile(pts):
    assert sorted(v.d(x, y) for x, y in combinations(pts, 2)) == [
        4 * (i * v.D) ** 2 for i in [4, 15, 16]
    ]
    return frozenset(pts)


def verify(S):
    lines = ["case,t,word,start,replace,by,result,reason"]
    import trees

    G = trees.universe()
    stats = {}
    for t, W in sorted(S.items()):
        ending = "crossing" if t else "endpoint"
        for w in sorted(W):
            tiles = v.word_tiles(w, t)
            for i, c in enumerate(w):
                for a, b in [
                    ("C", "aaaa"),
                    ("c", "xxxx"),
                    ("aaaa", "C"),
                    ("xxxx", "c"),
                ]:
                    if not w.startswith(a, i):
                        continue
                    r = w[:i] + b + w[i + len(a) :]
                    start = sum(v.abc[l][0] for l in w[:i])
                    p = v.move(v.U, 1, -start)
                    d = v.move(v.O, 1, -16)
                    h = (
                        v.move(v.O, 4, 16)
                        if a in ("C", "aaaa")
                        else v.move(v.O, -2, -16)
                    )
                    assert v.d(h, v.O) == v.d(d, v.O) == 4 * (16 * v.D) ** 2
                    assert v.det(v.O, d, h) == 240 * v.D * v.D

                    def f(j, k):
                        return v.add(
                            p, ((j * d[0] + k * h[0]) // 4, (j * d[1] + k * h[1]) // 4)
                        )

                    assert all(x % 4 == 0 for x in d + h)

                    def patch(letter):
                        for j in range(4):
                            if letter in ("C", "c"):
                                o, x, y, z = f(0, j), f(4, j), f(0, j + 1), f(4, j + 1)
                            else:
                                o, x, y, z = f(j, 0), f(j + 1, 0), f(j, 4), f(j + 1, 4)
                            if letter in ("C", "aaaa"):
                                yield check_tile((o, x, y))
                                yield check_tile((x, y, z))
                            else:
                                yield check_tile((o, x, z))
                                yield check_tile((o, y, z))

                    orig = list(patch(a))
                    new = list(patch(b))
                    assert {frozenset(u.v) for u in tiles[i : i + len(a)]} <= set(orig)
                    assert len(set(orig)) == len(set(new)) == 8
                    if r in W:
                        continue
                    outside = tiles[:i] + tiles[i + len(a) :]
                    R = (p, f(4, 0), f(4, 4), f(0, 4))

                    def clash_with(m):
                        def separated(poly, test):
                            return any(
                                all(v.det(o, q, u) <= 0 for u in test)
                                for o, q in zip(poly, poly[1:] + poly[:1])
                            )

                        return not separated(R, m.v) and not separated(m.v, R)

                    def inside(p):
                        x, y = p
                        return (
                            y >= 0
                            and 180 * x >= 48 * y
                            and 180 * x + 93 * y <= 180 * 141 * v.D
                        )

                    wall = not all(map(inside, R))
                    if not wall:
                        assert {
                            frozenset(u.v) for u in v.word_tiles(r, t)[i : i + len(b)]
                        } <= set(new)
                        for seed in [v.fixed("a", bool(t)), v.fixed("c", bool(t))]:
                            assert not any(map(clash_with, seed))
                    clash = wall or any(map(clash_with, outside))
                    assert (r in G[t]) == (not clash)
                    reason = (
                        "boundary" if wall else "neighbour" if clash else "exchange"
                    )
                    stats.setdefault((ending, a), [0, 0])[int(not clash)] += 1
                    lines.append(
                        ",".join(map(str, [ending, t, w, start, a, b, r, reason]))
                    )
    print("Rhombi [direct clash, exchange]", stats)
    report("blocked-rhombi.csv", ("\n".join(lines) + "\n").encode())
