"""Independent finite checks with exact expenditures. No Lean output is read."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")
counts = Counter()


def dot(p, x):
    return sum((a * b for a, b in zip(p, x, strict=True)), Q(0))


def expenditures(p, x):
    assert len(p) == len(x) > 0
    assert all(min(row) > 0 for row in p)
    assert all(min(row) >= 0 for row in x)
    a = tuple(tuple(dot(row, bundle) for bundle in x) for row in p)
    assert all(row[i] > 0 for i, row in enumerate(a))
    return a


def normalize(a):
    return tuple(tuple(c / row[i] for c in row) for i, row in enumerate(a))


def basis(w):
    return expenditures(w, [tuple(int(i == j) for j in range(len(w))) for i in range(len(w))])


@lru_cache(None)
def subsets(n):
    return tuple(s for m in range(n + 1) for s in combinations(range(n), m))


def closure(a, s, e):
    # Compare raw expenditures. A zero-length path is always present.
    reach = {i: {j for j in s if a[i][j] <= e * a[i][i]} | {i} for i in s}
    for k in s:
        for i in s:
            if k in reach[i]:
                reach[i].update(reach[k])
    return reach


def afriat(a, r):
    n = len(a)
    gaps = [abs(c - row[i]) for i, row in enumerate(a) for c in row if c != row[i]]
    m, M = min(gaps + [Q(1)]), max(gaps + [Q(1)])
    q = m / (m + M)
    u = [-q ** len(r[i]) for i in range(n)]
    lam = [-v / m for v in u]
    assert min(lam) > 0
    for j in range(n):
        vals = [u[i] + lam[i] * (a[i][j] - a[i][i]) for i in range(n)]
        assert min(vals) == u[j]
    counts["Afriat certificates"] += 1


def cycles(w):
    # Anchor each directed simple cycle at its least index.
    for s in subsets(len(w)):
        if len(s) >= 2:
            for rest in permutations(s[1:]):
                v = (s[0],) + rest
                costs = [w[v[i-1]][j] for i, j in enumerate(v)]
                yield frozenset(v), min(costs), max(costs)


def sample(w, extra=()):
    g = sorted({Q(0), Q(1), *extra, *(c for row in w for c in row if c <= 1)})
    return sorted(set(g) | {(a+b)/2 for a, b in zip(g, g[1:])})


def matrix(t, flags):
    # Row and column zero are the anchor. The input omits its unused label.
    n = len(t) + 1
    return basis([[Q(1) if i == j else t[j-1] if i < j else
                   t[i-1] / (2 if flags[i-1] else 1)
                   for j in range(n)] for i in range(n)])


def profile(a, prescribed=None, reconstruct=False):
    n = len(a)
    w = normalize(a)
    all_s = subsets(n)
    cs = list(cycles(w))
    counts["simple cycles"] += len(cs)
    # For each retained set take the least cycle maximum, capped at one.
    inside = {s: [(lo, hi) for v, lo, hi in cs if v.issubset(s)] for s in all_s}
    cut = {s: min([Q(1)] + [hi for _, hi in inside[s]]) for s in all_s}
    crit = tuple(max(cut[s] for s in all_s if n-len(s) <= k) for k in range(n))
    assert crit[-1] == 1 and list(crit) == sorted(crit)
    if prescribed:
        assert crit[:-1] == tuple(prescribed[0])
    table = {}
    for e in sample(w):
        costs = []
        for s in all_s:
            r = closure(a, s, e)
            ok = all(a[i][j] >= e*a[i][i] for j in s for i in r[j])
            # A weak cycle only obstructs when it contains a strict edge.
            assert ok == (not any(hi <= e and lo < e for lo, hi in inside[s]))
            assert (e <= cut[s] if ok else e >= cut[s])
            counts["subset tests"] += 1
            if ok:
                costs.append(n-len(s))
                if len(s) == n and e == 1:
                    afriat(a, r)
        table[e] = min(costs)
        assert 0 <= table[e] < n
        if prescribed:
            t, flags = prescribed
            assert table[e] == sum(v < e or (v == e and b) for v, b in zip(t, flags, strict=True))
    assert list(table.values()) == sorted(table.values())
    for k, b in enumerate(crit):
        for e, d in table.items():
            assert (d <= k) == (e < b or (e == b and table[b] <= k))
        counts["budget endpoints"] += 1
        counts["excluded"] += int(table[b] > k)
    if reconstruct:
        flags = tuple(table[b] > k for k, b in enumerate(crit[:-1]))
        built = matrix(crit[:-1], flags)
        # Equality on every edge level and open cell of the joint partition.
        for e in sample(normalize(built), table):
            def distance(data):
                return min(n-len(s) for s in all_s
                           if all(data[i][j] >= e*data[i][i] for j, row in
                                  closure(data, s, e).items() for i in row))
            assert distance(a) == distance(built)
        counts["reconstructions"] += 1
    counts["datasets"] += 1
    return crit, table


def main():
    half, third = Q(1, 2), Q(1, 3)
    for n in range(3, 13):
        a = basis([[1 if i == j else half if i < 3 and j == (i+1) % 3 else 2
                    for j in range(n)] for i in range(n)])
        r = closure(a, range(n), 1)
        assert all(a[i][j] > 1 or a[j][i] > 1 for i, j in combinations(range(n), 2))
        assert 2 in r[0] and a[2][0] < a[2][2]
    flat = basis([[1, 1], [1, 1]])
    assert profile(flat)[1][1] == 0 and flat[0][1] == flat[1][0] == 1
    print("WARP separations n=3..12 and two-way indifference: PASS")
    for values in product((half, Q(1), Q(2)), repeat=6):
        it = iter(values)
        a = basis([[1 if i == j else next(it) for j in range(3)] for i in range(3)])
        profile(a, reconstruct=True)
    print("All 729 ternary off-diagonal 3x3 matrices: PASS")
    rows = list(product(((1, 3), (2, 1)), ((1, 0), (0, 2), (1, 1))))
    for obs in product(rows, repeat=3):
        p, x = zip(*obs)
        a = expenditures(p, x)
        profile(a, reconstruct=True)
        scaled = expenditures([[v*(i+1) for v in row] for i, row in enumerate(p)], x)
        assert normalize(scaled) == normalize(a)
    print("All 216 ordered three-observation panels on six price/bundle pairs: PASS")
    for n in range(5):
        for t in combinations_with_replacement((third, 2*third, Q(1)), n):
            for flags in product((False, True), repeat=n):
                profile(matrix(t, flags), (t, flags))
                counts["marked schedules"] += 1
    for n in range(1, 6):
        for threshold in (half, Q(1)):
            for mark in (False, True):
                t, flags = (threshold,)*n, (mark,)*n
                c, d = profile(matrix(t, flags), (t, flags))
                assert c[0] == threshold and d[threshold] == (n if mark else 0)
    t = (third, 2*third, 2*third, Q(1))
    flags = (False, True, False, True)
    crit, d = profile(matrix(t, flags), (t, flags))
    assert [d[e] for e in (third, half, 2*third, Q(5,6), 1)] == [0,1,2,3,4]
    print("Five-row example: CCEI=1/3, HM=1, d(1/3,1/2,2/3,5/6,1)=(0,1,2,3,4)")
    # A panel whose unique optimal survivor sets cannot be nested.
    low = {(0, 1), (0, 2)}
    high = {(1, 3), (2, 4)}
    def price(i, j):
        pair = tuple(sorted((i, j)))
        return 1 if i == j else third if pair in low else 2*third if pair in high else 2
    panel = basis([[price(i, j) for j in range(5)] for i in range(5)])
    for e, deleted in [(half, (0,)), (Q(1), (1, 2))]:
        candidates = []
        for s in subsets(5):
            r = closure(panel, s, e)
            if all(panel[i][j] >= e*panel[i][i] for j in s for i in r[j]):
                candidates.append(tuple(i for i in range(5) if i not in s))
        assert [s for s in candidates if len(s) <= len(deleted)] == [deleted]
    print("Separate nonnested example: unique deletions {0} at 1/2 and {1,2} at 1")
    for key, value in sorted(counts.items()):
        print(f"{key}: {value}")
    print("PASS | exact rational arithmetic | no tolerance or random sampling")


if __name__ == "__main__":
    main()
