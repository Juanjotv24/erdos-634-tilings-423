from itertools import product
from apex import Z, add, scale, subtract

A = (48, 180)


def apex_steps(admite):
    def v(k, t):
        return add(A, scale(t, Z(k)))

    central = {frozenset((A, v(4, -l), v(2, 31 - l))) for l in (15, 16)}
    groups = [{u for u in central if admite(u)}]
    assert groups[0]
    enlaces = {}
    excluye = set()
    for k in (0, 6):
        words = []
        d = 1 if k == 6 else -1
        for steps in product((15, 16), repeat=4):
            t = 0
            P = []
            for l in steps:
                P.append(
                    frozenset(
                        (
                            v(k, d * t),
                            v(k, d * (t + l)),
                            add(
                                v(k, d * t), scale(d * (l - 31), Z(4 if d == 1 else 2))
                            ),
                        )
                    )
                )
                t += l
            if all(map(admite, P)):
                words.append(P)
        assert words
        for j in range(4):
            G = {p[j] for p in words}
            groups.append(G)
            for u in G:
                if j < 3:
                    enlaces[u] = {p[j + 1] for p in words if p[j] == u}
                for w in G - {u}:
                    excluye.add(frozenset((u, w)))
    return groups, enlaces, excluye
