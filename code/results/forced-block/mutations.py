from replay import evidence
import fourth_joint as v
from pathlib import Path
import gzip, json

if not __debug__:
    raise RuntimeError("Run without -O")
with gzip.open((evidence / "censayo61.cert.gz"), "rt") as f:
    D, M, C, P = json.load(f)


def reject(fn, *args):
    try:
        fn(*args)
    except AssertionError:
        return True
    return False


hip = [i for i, f in enumerate(C) if min(f) > 1]
assert len(hip) == 5
for i in hip:
    assert reject(v.logic, C[:i] + [[1]] + C[i + 1 :], P, len(M))
assert reject(v.logic, C, P[:-1] + [[[], []]], len(M))

assert reject(v.geometry, D, M, [[6]])
assert reject(v.geometry, D, M, [[-2, -2]])
print("8 fourth-joint mutations rejected")
