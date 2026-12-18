from replay import evidence

from five import *


def must_fail(f, *args):
    try:
        f(*args)
    except AssertionError:
        return
    raise RuntimeError("Accepted a corrupted proof")


def table():
    for x in (4, 8):
        B = {0: x, 3: 3, 6: 12 - x}
        Q = dict(enumerate((48, 12, -45, 12, 48)))
        H, K = {}, {}
        for j in range(-1, 5):
            H[j], r = divmod(Q.get(j, 0) - B.get(j + 1, 0) - 4 * B.get(j, 0), 4)
            assert not r
            H[j] += H.get(j - 2, 0)
            K[j] = B.get(j + 1, 0) - H.get(j - 1, 0)
        assert all(H.values()) and all(K.values())
        for j in range(-1, 7):
            assert H.get(j - 2, 0) + K.get(j - 1, 0) == B.get(j, 0)
            assert 4 * H.get(j, 0) + H.get(j - 1, 0) + K.get(j, 0) + 4 * K.get(
                j - 1, 0
            ) == Q.get(j, 0)
        print(x, list(H.values()), list(K.values()))


if __name__ == "__main__":
    table()
    with gzip.open((evidence / ("241.cert.gz")), "rt") as f:
        D, m, C, P = json.load(f)
    must_fail(logic, C, P[:-1], len(m))
    must_fail(logic, C, [[[], [0]]], len(m))
    must_fail(logic, C, [[[], [-1]]], len(m))
    with gzip.open((evidence / ("151.cert.gz")), "rt") as f:
        D, m, C, P = json.load(f)

    must_fail(geometry, 151, D, m, [[1], [-1]])
    print("OK 4 mutations rejected")
