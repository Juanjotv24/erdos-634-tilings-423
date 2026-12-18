import mixed as m
import corner as g
from itertools import product

assert __debug__


fin = {0}
possible = set()
for t in range(51):
    if t not in fin:
        continue
    for step in (4, 15, 16):
        if step == 15 and t < 16:
            continue
        if step == 16 and t + step <= 50:
            possible.add(t + step)
        fin.add(t + step)
assert possible == {16, 20, 24, 28, 32, 36, 40, 44, 47, 48}
print("beta", sorted(possible))
dist = {15 * i + 16 * j for i, j in product(range(4), repeat=2) if i + j}
assert dist == {15, 16, 30, 31, 32, 45, 46, 47, 48, 61, 62, 63, 77, 78, 93}
print("apex_steps", sorted(dist))
n = 0


def reject(fn, *args):
    global n
    try:
        fn(*args)
    except AssertionError:
        n += 1
        return
    raise RuntimeError("Mutation accepted")


for module, distances, kinds in [
    (g, sorted(possible), ("a0", "b1")),
    (m, (77, 78, 93), ("b1", "a", "c0")),
]:
    for t, kind in product(distances, kinds):
        D, p, C, P = module.load(kind, t)
        reject(module.logic, C, P[:-1], len(p))
        reject(module.logic, C, [[[], []]], len(p))
        p[2][3][0] += 300 * D
        reject(module.geometry, kind, D, p, C, t)
assert n == 87
print("OK", n, "mutations rejected")
