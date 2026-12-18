from replay import evidence, report

"""Combine tree and rule exclusions without double counting."""
import csv, sys, gzip, json
from pathlib import Path
import rules, trees, geometry as v


def mutations():
    m, rows = json.loads(
        gzip.decompress((evidence / "rules/a12.json.gz").read_bytes())
    )[0]
    mapping = dict(v.readtile(p) for p in m)
    w, r = rows[0]
    assert w == "aaabccc"

    def reject(q):
        try:
            rules.check("a12", [(w, q)], mapping)
        except (AssertionError, KeyError, StopIteration, RuntimeError, ValueError):
            return
        raise AssertionError("Mutation accepted")

    reject(r[:-1])
    reject(r + [0])
    reject([*r[:2], 6, *r[3:]])
    reject([*r[:4], -1, *r[5:]])
    pos = 0
    while True:
        j = pos + 5 + r[pos + 4]
        if r[j]:
            break
        pos = j + 1
    reject([*r[: j + 2], 10**9, *r[j + 3 :]])
    reject([*r[:j], r[j] - 1, *r[j + 3 :]])
    print("6 rule mutations rejected")


def main(pending):
    G = trees.universe()
    E = pending["c0"]
    A = pending["a0"]
    assert E <= A <= G[0] and len(E) == 200 and A - E == {"CxxCaC", "CxxaaaaaC"}
    assert sum(w[0] == "a" for w in E) == 60
    table = [
        "case,t,initial,tree_exclusions,rule_exclusions,total_exclusions,pending_words,length_patterns,rules_used"
    ]
    rest = ["case,t,word,lengths,initial_angles"]

    def lengths(w):
        return "-".join(str(v.abc[c][0]) for c in w)

    def ang(w):
        return "".join({4: "A", 15: "B", 16: "G"}[v.abc[c][1]] for c in w)

    total = 0
    proof_count = 0
    S = {}
    for t in range(0, 57, 4):
        case = "crossing" if t else "endpoint"
        prev = pending["a" + str(t)] if t else E
        new, n = rules.dag("a" + str(t)) if t else (set(), 0)
        assert new <= prev <= G[t]
        if t == 12:
            assert new == {"aaabccc"}
        S[t] = prev - new
        total += n
        proof_count += len(new)
        data = [
            case,
            t,
            len(G[t]),
            len(G[t]) - len(prev),
            len(new),
            len(G[t]) - len(S[t]),
            len(S[t]),
            len({lengths(w) for w in S[t]}),
            n,
        ]
        table.append(",".join(map(str, data)))
        for w in sorted(S[t]):
            rest.append(",".join((case, str(t), w, lengths(w), ang(w))))
    assert {p.name for p in (evidence / "rules").glob("*.gz")} == {
        "a%d.json.gz" % t for t in (4, 8, 12, 16, 32, 36, 40, 44, 48, 52, 56)
    }
    assert [len(S[t]) for t in range(4, 57, 4)] == [
        0,
        0,
        0,
        17,
        16,
        14,
        11,
        5,
        3,
        2,
        1,
        3,
        12,
        19,
    ]
    crossing = set.union(*(W for t, W in S.items() if t))
    assert (
        total == 393312
        and len(crossing) == 103
        and proof_count == 44
        and len(rest) == 304
    )
    assert {w[0] for w in crossing} == {"C"}
    assert all(w.startswith("CC") for t in (32, 36, 40, 44) for w in S[t])
    assert S[44] == {"CCxxxyxxxx"}
    for t in range(44, 57, 4):
        assert all(w.endswith("y" + "x" * ((60 - t) // 4)) for w in S[t])
    for t, W in S.items():
        if t:
            for w in W:
                first = v.word_tiles(w, t)[0]
                assert set(first.v) == {v.U, (76 * v.D, 4 * v.D), (61 * v.D, 4 * v.D)}
    for file, L in [("counts.csv", table), ("survivors.csv", rest)]:
        data = ("\n".join(L) + "\n").encode()
        report(file, data)
    print(
        "Rules",
        total,
        "new exclusions",
        proof_count,
        "crossing",
        len(crossing),
        "patterns",
        len({lengths(w) for w in crossing}),
        "endpoint",
        len(E),
    )
    mutations()
    import rhombi

    rhombi.verify(S)
