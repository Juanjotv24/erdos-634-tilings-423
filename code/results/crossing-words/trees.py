from replay import evidence, report

"""Recompute the bank alphabets and replay the proof trees."""
from pathlib import Path
import json, gzip, itertools
import geometry as v
from alphabet import group_words, start_of_b


def universe():
    # Independent enumeration by recursive concatenation.
    tr = {4: "ax", 15: "by", 16: "cC"}

    def rec(n, b):
        if not n and not b:
            yield ""
        for k, r in tr.items():
            if k <= n and (k != 15 or b):
                for suf in rec(n - k, b - (k == 15)):
                    for a in r:
                        if not (suf and a in "ab" and suf[0] in "xy"):
                            yield a + suf

    out = {}
    for n, b in [(60, 0), (75, 1)]:
        for w in rec(n, b):
            if w[0] not in "aC" or b and w[-1] in "ab":
                continue
            t = start_of_b(w)
            if t == 60:
                continue
            out.setdefault(t, set()).add(w)
    return out


def mutations():
    raw = json.loads(gzip.decompress((evidence / "trees/a12.json.gz").read_bytes()))
    m, rows = raw[0]
    mapping = dict(v.readtile(p) for p in m)
    w, r = next((x, y) for x, y in rows if y[4] > 0)

    def reject(q):
        try:
            v.check("a12", [(w, q)], mapping)
        except (AssertionError, KeyError, StopIteration, RuntimeError, ValueError):
            return
        raise AssertionError("Mutation accepted")

    reject(r[:-1])
    reject(r + [0])
    reject([*r[:2], 7, *r[3:]])
    reject([*r[:4], 0])
    reject([*r[:5], r[0], *r[6:]])
    print("5 tree mutations rejected")


def main():
    G = universe()
    assert G == {t: set(W) for t, W in group_words().items()}
    assert len(G[0]) == 1673 and sum(len(s) for t, s in G.items() if t) == 6081
    rows = ["branch,t,initial,excluded,pending_words,lengths,tree_nodes"]
    tail = ["branch,t,word,lengths,initial_angles"]
    pending = {}
    nodes = 0
    for code in ["a0", "c0"] + ["a" + str(t) for t in range(4, 57, 4)]:
        t = int(code[1:])
        used, n = v.verify(code)
        assert used <= G[t]
        pending_words = G[t] - used
        pending[code] = pending_words
        nodes += n

        def lengths(w):
            return "-".join(str(v.abc[c][0]) for c in w)

        def ang(w):
            return "".join({4: "A", 15: "B", 16: "G"}[v.abc[c][1]] for c in w)

        label = "61" + code[0] if not t else "crossing"
        line = [
            label,
            t,
            len(G[t]),
            len(used),
            len(pending_words),
            len({lengths(w) for w in pending_words}),
            n,
        ]
        rows.append(",".join(map(str, line)))
        for w in sorted(pending_words):
            tail.append(",".join([label, str(t), w, lengths(w), ang(w)]))
    for file, L in [("tree-counts.csv", rows), ("tree-survivors.csv", tail)]:
        data = ("\n".join(L) + "\n").encode()
        report(file, data)
    assert nodes == 495130
    print("Nodes", nodes)
    print(
        "Endpoint union",
        len(pending["a0"] | pending["c0"]),
        "only 61a",
        sorted(pending["a0"] - pending["c0"]),
        "only 61c",
        sorted(pending["c0"] - pending["a0"]),
    )
    crossing = set.union(
        *(W for code, W in pending.items() if code not in ("a0", "c0"))
    )
    print(
        "Crossing",
        len(crossing),
        "of",
        6081,
        "lengths",
        len({lengths(w) for w in crossing}),
        "of",
        len({lengths(w) for t in G if t for w in G[t]}),
    )
    print("t=12", sorted(pending["a12"]))
    mutations()
    return pending


if __name__ == "__main__":
    main()
