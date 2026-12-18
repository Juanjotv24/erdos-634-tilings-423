"""Enumerate in a finite direction band, then check every solution exactly.

English adaptation of the independent audit script rigidez_test.py.
Run without -O. Use run_all.py for the parameter sets in Section 4.
"""
import sys
from fractions import Fraction as Fr
from math import gcd
from ortools.sat.python import cp_model


def run(e, f, k, L, U, maxsol=50, verbose=True):
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert L <= 0 and U >= 3 and k >= 1
    assert gcd(e, f) == 1 and 0 < e < f
    a, b, c = e * f, f * f - e * e, f * f
    r = Fr(e, f)
    # z^n in basis (1,z): z^{n+1} = r z^n - z^{n-1}
    zp = {0: (Fr(1), Fr(0)), 1: (Fr(0), Fr(1))}
    for n in range(2, U + 4):
        x1, y1 = zp[n - 1]; x0, y0 = zp[n - 2]
        zp[n] = (r * x1 - x0, r * y1 - y0)
    for n in range(-1, L - 4, -1):  # z^{n} = r z^{n+1} - z^{n+2}
        x1, y1 = zp[n + 1]; x2, y2 = zp[n + 2]
        zp[n] = (r * x1 - x2, r * y1 - y2)
    # clear denominators
    den = 1
    for v in zp.values():
        for q in v:
            den = den * q.denominator // gcd(den, q.denominator)
    Z = {n: (int(v[0] * den), int(v[1] * den)) for n, v in zp.items()}

    def mul(s, n):
        return (s * Z[n][0], s * Z[n][1])

    def add(p, q):
        return (p[0] + q[0], p[1] + q[1])

    def det(p, q):
        return p[0] * q[1] - p[1] * q[0]

    # check the closing identities
    for j in range(L, U - 2):
        H = [mul(c, j), mul(b, j + 2), mul(a, j + 3)]
        K = [mul(a, j), mul(b, j + 1), mul(c, j + 3)]
        for T in (H, K):
            assert add(add(T[0], T[1]), T[2]) == (0, 0)
    classes = []  # edge vectors with their line indices
    for j in range(L, U - 2):
        H = [(c, j), (b, j + 2), (a, j + 3)]
        K = [(a, j), (b, j + 1), (c, j + 3)]
        for T in (H, K):
            for s in (1, -1):
                classes.append([(mul(s * ln, n), n) for ln, n in T])
    # target Delta_k = k * H_0
    V = [(0, 0), mul(k * c, 0)]
    V.append(add(V[1], mul(k * b, 2)))
    assert det((V[1][0] - V[0][0], V[1][1] - V[0][1]), (V[2][0] - V[0][0], V[2][1] - V[0][1])) > 0

    def inside(p):
        for i in range(3):
            A, B = V[i], V[(i + 1) % 3]
            if det((B[0] - A[0], B[1] - A[1]), (p[0] - A[0], p[1] - A[1])) < 0:
                return False
        return True

    steps = set()
    for T in classes:
        for v, n in T:
            steps.add(v); steps.add((-v[0], -v[1]))
    pool = {V[0]}
    q = [V[0]]
    for p in q:
        for d in steps:
            w = add(p, d)
            if w not in pool and inside(w):
                pool.add(w); q.append(w)
    # placements
    tiles = []
    for p in pool:
        for T in classes:
            p1 = add(p, T[0][0]); p2 = add(p1, T[1][0])
            if p1 in pool and p2 in pool:
                assert det(T[0][0], T[1][0]) > 0  # counterclockwise
                tiles.append(((p, p1, p2), (T[0][1], T[1][1], T[2][1])))
    # edge u->v on line of index n: +1 at (u,n), -1 at (v,n)
    def contrib(verts, idx):
        out = {}
        for i in range(3):
            u, v, n = verts[i], verts[(i + 1) % 3], idx[i]
            out[(u, n)] = out.get((u, n), 0) + 1
            out[(v, n)] = out.get((v, n), 0) - 1
        return out
    target = contrib(V, (0, 2, 3))
    m = cp_model.CpModel()
    X = [m.NewBoolVar(f"x{i}") for i in range(len(tiles))]
    rows = {}
    for i, (vs, idx) in enumerate(tiles):
        for key, s in contrib(vs, idx).items():
            rows.setdefault(key, []).append((i, s))
    for key in set(rows) | set(target):
        m.Add(sum(s * X[i] for i, s in rows.get(key, [])) == target.get(key, 0))
    m.Add(sum(X) == k * k)  # redundant (area)

    class CB(cp_model.CpSolverSolutionCallback):
        def __init__(s):
            super().__init__(); s.sols = []
        def on_solution_callback(s):
            s.sols.append([i for i in range(len(X)) if s.Value(X[i])])
            if len(s.sols) >= maxsol:
                s.StopSearch()
    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 600
    cb = CB()
    st = solver.Solve(m, cb)
    status = solver.StatusName(st)
    # check every returned solution independently
    def area2(t):
        p, q_, r_ = t
        return det((q_[0] - p[0], q_[1] - p[1]), (r_[0] - p[0], r_[1] - p[1]))
    def sep(U_, W_):
        for i in range(3):
            A, B = U_[i], U_[(i + 1) % 3]
            if all(det((B[0] - A[0], B[1] - A[1]), (w[0] - A[0], w[1] - A[1])) <= 0 for w in W_):
                return True
        return False
    # Compare actual placements to the two explicit tilings in the text.
    def expected(flip):
        def point(i,j):
            if flip:
                return add(mul(-j*c,3),mul(i*a,0))
            return add(mul(-i*a,3),mul(j*c,0))
        out = set()
        for i in range(k):
            for j in range(k-i):
                use = flip and i < f and j < e
                def at(x,y):
                    if use:
                        return point(x,y)
                    return add(mul(-x*a,3),mul(y*c,0))
                d = [at(i+1,j),at(i,j+1)]
                out.add(frozenset(d+[at(i,j)]))
                if i+j+2 <= k:
                    out.add(frozenset(d+[at(i+1,j+1)]))
        return frozenset(out)
    grid = 0
    observed = set()
    for sol in cb.sols:
        Ts = [tiles[i][0] for i in sol]
        observed.add(frozenset(frozenset(t) for t in Ts))
        assert sum(map(area2, Ts)) == area2(V)
        for i in range(len(Ts)):
            for j in range(i + 1, len(Ts)):
                assert sep(Ts[i], Ts[j]) or sep(Ts[j], Ts[i])
        if all(set(tiles[i][1]) == {0, 2, 3} for i in sol):
            grid += 1
    if status != "OPTIMAL":
        raise RuntimeError(f"Enumeration incomplete ({status})")
    if k <= e+f:
        targets = {expected(False)}
        if k == e+f:
            targets.add(expected(True))
        assert len(observed) == len(cb.sols) == len(targets)
        assert observed == targets
    if verbose:
        print(f"(e,f)=({e},{f}) k={k} band[{L},{U}] vertices={len(pool)} placements={len(tiles)} "
              f"status={status} solutions={len(cb.sols)} (only directions 0,2,3: {grid})", flush=True)
    return len(cb.sols), status, cb.sols, tiles


if __name__ == "__main__":
    run(*map(int, sys.argv[1:6]))
