from replay import evidence, report

"""Verify seven exclusions, area tests, local coverage and obstructions."""
from gaps import *
from areas44 import faces_of, exterior, det, edges_of, F
from gap_rules import check
from area_masks import reduce_sets
import json, gzip, sys

axes = cuts + [16, 31, 46]
pairs = [groups(L(i) if i in cuts else wall(i)) for i in axes]


def fixedmask(m):
    return seed | {p[int(c)] for c, p in zip(m, pairs)}


def human(p):
    return "(" + ",".join(str(F(x, D)) for x in p) + ")"


def simple(ts):
    for i, t in enumerate(ts):
        for j, (p, k, w) in enumerate(t.inc):
            if (p, k, w) in v.WALL:
                continue
            if not any(
                all(a == b or not v.overlap(a, b) for b in ts)
                for a in v.options(p, k, -w)
            ):
                return i, j
    return None


def blocked(ts):
    # Tile 113 has no compatible response in the presence of tile 108.
    t = ts[113]
    p, k, w = t.inc[4]
    assert p == (7474 * D // 64, 375 * D // 8) and (p, k, w) not in v.WALL
    assert all(
        any(v.overlap(a, b) for b in (ts[108], t) if b != a)
        for a in v.options(p, k, -w)
    )
    print("Original patch blocked", human(p), k, w)


def rhombus(i):
    p = L(i)
    q = L(i + 16)
    h = v.move(O, 4, 16) if i == 0 else v.move(O, -2, -16)
    return (p, q, v.add(q, h), v.add(p, h))


def witness(ts, i):
    # Find a point strictly inside a tile on an open side.
    for j, (a, b) in enumerate(edges_of(rhombus(i))):
        if j == 0:
            continue
        for n, t in enumerate(ts):
            lo, hi = F(0), F(1)
            for x, y in edges_of(t.v):
                m = det(x, y, a)
                d = det(x, y, b) - m
                if d > 0:
                    lo = max(lo, F(-m, d))
                elif d < 0:
                    hi = min(hi, F(-m, d))
                elif m <= 0:
                    hi = -1
                    break
            if lo < hi:
                u = (lo + hi) / 2
                P = tuple(x + u * (y - x) for x, y in zip(a, b))
                assert all(det(x, y, P) > 0 for x, y in edges_of(t.v))
                return f"{j}/{n}/{u}"
    raise AssertionError("Missing transverse intersection")


def cover(ts):
    for a, b in exterior([a.v for a in ts], D):
        if any(det(x, y, a) == det(x, y, b) == 0 for x, y in edges_of((O, B, A))):
            continue
        assert max(a[0], b[0]) < 59 * D or min(a[1], b[1]) > 37 * D, (
            human(a),
            human(b),
        )


def local_blocks(patches):
    plans = [
        ("00", "000000000000", [93, 95, 101, 109, 116], [(109, 4), (95, 2)]),
        ("01", "000100000000", [96, 98, 101, 117], [(101, 4), (96, 1)]),
        ("10", "100000000000", [99, 103, 115, 130, 132], [(103, 4), (130, 4), (-1, 2)]),
        ("11", "100110000000", [81, 96, 102, 131], [(102, 4), (96, 0)]),
    ]

    def read(key):
        return [v.readtile(row)[1] for row in patches[key]]

    for tag, key, ids, plan in plans:
        ts = read(key)
        core = {ts[i] for i in ids}
        group = [k for k in patches if k != "original" and k[0] + k[3] == tag]
        assert len(group) == 8 and all(core <= set(read(k)) for k in group)
        more = []
        for n, (i, j) in enumerate(plan):
            t = ts[i] if i >= 0 else more[0]
            assert t in core
            p, k, w = t.inc[j]
            cand = v.options(p, k, -w)
            assert len(cand) == 12 and (p, k, w) not in v.WALL
            L = [a for a in cand if all(a == b or not v.overlap(a, b) for b in core)]
            assert len(L) == int(n + 1 < len(plan)) and core.isdisjoint(L)
            core.update(L)
            more.extend(L)
        print(
            "Obstruction",
            tag,
            len(ids),
            "tiles",
            len(more),
            "steps, last point",
            human(p),
        )


def validate():
    # A tile separating two regions of nonintegral area.
    test = [((31, 0), (47, 0), (16, 60))]
    assert sorted(v.d(a, b) for a, b in edges_of(test[0])) == [
        64 * l * l for l in (4, 15, 16)
    ]
    assert [a for a, r in faces_of(test, 4)] == [F(31, 16), F(6721, 16)]
    h = v.move(O, -2, -16)
    for i in [36, 40, 63, 67, 71]:
        assert set(pairs[axes.index(i)][0].v) == {
            L(i),
            v.add(L(i), h),
            v.add(L(i + 4), h),
        }
    for i in [31, 46]:
        assert set(pairs[axes.index(i)][0].v) == {
            wall(i),
            v.move(wall(i), 4, 4),
            v.move(wall(i + 15), 4, 4),
        }
    assert len(seed) == 54
    assert all(len(p) == 2 for p in pairs)
    assert len(seed | set(sum(pairs, []))) == 78
    assert all(all(v.point(p) for p in t.v) for t in seed)
    assert not any(v.overlap(a, b) for a, b in combinations(seed, 2))
    assert [a for a, r in faces_of([t.v for t in seed], D)] == [369]
    assert all(
        all(v.point(p) for p in t.v) and not any(v.overlap(t, z) for z in seed)
        for pair in pairs
        for t in pair
    )
    for i, pair in zip(axes, pairs):
        point = L(i) if i in cuts else wall(i)
        assert all(point in a.v for a in pair)
        assert v.overlap(*pair)
    assert all(
        all(not v.overlap(a, b) for a, b in product(g, h))
        for g, h in combinations(pairs, 2)
    )
    masks = reduce_sets()
    assert len(masks) == 4096 and set(masks.values()) == {(357,)}
    used = set()
    rules = 0
    proofs = json.loads(gzip.decompress((evidence / "rules.json.gz").read_bytes()))
    for rows, lines in proofs:
        m = dict(v.readtile(row) for row in rows)
        assert len(m) == len(rows)
        mask, proof = lines[0]
        tags, n = check("a44", lines, m)
        assert tags == [mask] and mask.count("1") == 1 and mask.count("-") == 11
        j = mask.index("1")
        assert j not in used
        used.add(j)
        rules += n
        print(
            "Forced", j + 1, axes[j], n, "rules", *[human(pt) for pt in pairs[j][0].v]
        )
        for bad in [[(mask.replace("1", "-"), proof)], [(mask, proof[:-1])]]:
            try:
                check("a44", bad, m)
            except (AssertionError, ValueError, KeyError, StopIteration, RuntimeError):
                continue
            raise AssertionError("Mutation accepted")
    assert used == {1, 2, 5, 6, 7, 10, 11}
    live = {s for s in masks if all(s[i] == "0" for i in used)}
    print("Rules", rules, "mutations rejected", 2 * len(used), "remaining", len(live))
    assert rules == 23073 and len(live) == 32
    patches = json.loads(gzip.decompress((evidence / "patches.json.gz").read_bytes()))
    assert set(patches) == live | {"original"}
    result = ["mask,tiles,free_area,cut_U,cut_Q"]
    for key, rows in sorted(patches.items()):
        ts = [v.readtile(row)[1] for row in rows]
        assert len(ts) == len(set(ts)) <= 423
        assert all(v.point(p) for t in ts for p in t.v)
        assert not any(v.overlap(a, b) for a, b in combinations(ts, 2))
        assert seed <= set(ts)
        faces = faces_of([a.v for a in ts], D)
        assert [a for a, r in faces] == [423 - len(ts)]
        cover(ts)
        if key == "original":
            assert len(ts) == 154
            blocked(ts)
        else:
            assert fixedmask(key) <= set(ts)
            assert simple(ts) is None, (key, simple(ts))
        result.append(
            ",".join(
                map(str, [key, len(ts), faces[0][0], witness(ts, 0), witness(ts, 59)])
            )
        )
    local_blocks(patches)

    data = ("\n".join(result) + "\n").encode()
    report("patches.csv", data)
    print("32 patches plus original. Coverage, areas and both intersections OK")


if __name__ == "__main__":
    validate()
