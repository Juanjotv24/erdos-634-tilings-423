"""Reverse unit propagation. Clause hints are zero-based, variable IDs start at one."""


def logic(C, proof, n):
    base = list(C)
    for row, hints in proof:
        assert all(type(x) is int and 0 < abs(x) < n for x in row)
        false_literals = set(row)
        assert not any(-x in false_literals for x in row)
        conflict = False
        for i in hints:
            assert type(i) is int and 0 <= i < len(base) and not conflict
            free = 0
            for v in base[i]:
                if v not in false_literals:
                    if -v in false_literals:
                        break
                    assert not free
                    free = v
            else:
                if free:
                    false_literals.add(-free)
                else:
                    conflict = True
        assert conflict
        base.append(row)
    assert proof and base[-1] == []
