"""Exact finite checks for Plagne's restricted self-sum inequality.

Use Python 3.9 or later, with assertions enabled. The default run checks
small groups, levels of weighted sums, index-two decompositions, and
explicit examples. It also tests several stronger statements on bounded
domains. The optional --extended run widens the finite searches.

All arithmetic is integral. There is no sampling, file input, network
access, or dependency outside the standard library. No computation is
needed for the proof in main.tex.
"""

import json
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, prod


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@lru_cache(None)
def ordinary(n, x, y):
    assert 1 <= x <= n and 1 <= y <= n
    return min(d * ((x - 1) // d + (y - 1) // d + 1) for d in divisors(n))


def mu(n, m):
    return ordinary(n, m, m)


def summation(A, B, add, restrict=False):
    return {add[i][j] for i in A for j in B if not restrict or i != j}


class Group:
    """Product of cyclic groups indexed in lexicographic order, with identity 0."""

    def __init__(self, mods):
        self.mods = mods
        self.n = prod(mods)
        self.elements = tuple(product(*(range(d) for d in mods)))
        self.index = {x: i for i, x in enumerate(self.elements)}
        self.add = [
            [self.index[tuple((a + b) % d for a, b, d in zip(x, y, mods))] for y in self.elements]
            for x in self.elements
        ]
        self.sub = [[row.index(k) for k in range(self.n)] for row in self.add]
        self.all = set(range(self.n))
        self.cache = {}

    def sums(self, A, B):
        return summation(A, B, self.add)

    def S(self, A):
        return summation(A, A, self.add, True)

    def cosets(self, A, H):
        return {min(self.add[a][h] for h in H) for a in A}

    def period(self, V):
        key = frozenset(V)
        if key not in self.cache:
            self.cache[key] = {g for g in self.all if all(self.add[g][v] in V for v in V)}
        return self.cache[key]


def all_groups(bound):
    # Invariant factors, with trivial factors suppressed.
    def factors(n, prev):
        if n == 1:
            yield ()
        for d in divisors(n):
            if d > 1 and d % prev == 0:
                for rest in factors(n // d, d):
                    yield (d,) + rest

    return [mods for n in range(2, bound + 1) for mods in factors(n, 1)]


def buckets(Q, p, w):
    """Return restricted lower heights b and ordinary interval heights u."""
    # Compute independently at the output, using subtraction in the quotient.
    bs, us = [], []
    for k in range(Q.n):
        b = u = 0
        for i, j in enumerate(row[k] for row in Q.sub):
            if i > j or not w[i] or not w[j]:
                continue
            v = w[i] + w[j] - 1
            u = max(u, v)
            b = max(b, v - 2 * (i == j))
        bs.append(min(b, p))
        us.append(min(u, p))
    return bs, us


def subsets(n):
    for m in range(1, n + 1):
        yield from combinations(range(n), m)


def opt(n, x, y):
    costs = {d: ((x - 1) // d + (y - 1) // d + 1) * d for d in divisors(n)}
    v = min(costs.values())
    return v, {d for d in costs if costs[d] == v}


def table(mods):
    group = list(product(*(range(d) for d in mods)))
    index = {v: i for i, v in enumerate(group)}
    return tuple(
        tuple(index[tuple((x + y) % d for x, y, d in zip(a, b, mods))] for b in group)
        for a in group
    )


def sums(add, A):
    S = {add[i][j] for i, j in combinations(A, 2)}
    T = {add[i][j] for i in A for j in A}
    return S, T


def profile(add, w, p):
    b, u = [0] * len(w), [0] * len(w)
    for i, x in enumerate(w):
        if x:
            k = add[i][i]
            b[k] = max(b[k], min(p, 2 * x - 3))
            u[k] = max(u[k], min(p, 2 * x - 1))
            for j in range(i):
                if w[j]:
                    k = add[i][j]
                    c = min(p, x + w[j] - 1)
                    b[k] = max(b[k], c)
                    u[k] = max(u[k], c)
    return tuple(b), tuple(u)


def split_intervals(add, w, p):
    rows = [set() for _ in w]
    points = [(i, t) for i, x in enumerate(w) for t in range(x)]
    for i, a in points:
        for j, b in points:
            rows[add[i][j]].add((a + b) % p)
    return rows


def reconstruct(mods, p, A, S, add, low, high, conflict_hist=None):
    """Use canonical representatives modulo the quotient of the last factor."""
    s = mods[-1] // p
    n = prod(mods)
    X = [[] for _ in add]
    for a in A:
        X[(a // (s * p)) * s + a % s].append((a // s) % p)
    rows = [set() for _ in add]
    for i, Xi in enumerate(X):
        for j in range(i + 1):
            k = add[i][j]
            carry = (i % s + j % s) // s
            for x in Xi:
                for y in X[j]:
                    if i != j or x != y:
                        rows[k].add((x + y + carry) % p)
    actual = {((k // s) * p + a) * s + k % s for k, row in enumerate(rows) for a in row}
    assert actual == S
    w = tuple(map(len, X))
    assert all(len(row) >= t for row, t in zip(rows, low))
    ordinary = mu(n, len(A))
    D, B, R = sum(high) - sum(low), sum(high) - ordinary, len(S) - sum(low)
    assert min(D, B, R) >= 0
    assert D - B - R - 2 == ordinary - 2 - len(S)
    assert (len(S) <= ordinary - 3) == (D > B + R + 2)
    if p == 2:
        assert R == sum(t == 1 and len(row) == 2 for row, t in zip(rows, low))
        if conflict_hist is not None:
            conflict_hist.setdefault(w, Counter())[R] += 1
    return w


def consistent(rows):
    """Integer masks, with the right side stored at bit zero."""
    pivots = {}
    for row in rows:
        while row > 1:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
        if row == 1:
            return False
    return True


def binary_minimum(add, w, b, s, carry_on=True):
    """Minimize the number of outputs with conflicting bits for a kernel of order two.

    On outputs of lower height one, require every contributing pair
    to give the same bit. A singleton input contributes its variable,
    a double fibre paired with itself contributes 1, and each pair
    contributes its carry. Remove the fewest whole outputs for which
    the remaining equations have a simultaneous solution.
    """
    # Each output bit has its own column. Removing it costs one whole bucket.
    constraints = {k: [] for k, v in enumerate(b) if v == 1}
    for i, x in enumerate(w):
        for j in range(i + 1):
            k = add[i][j]
            if k not in constraints or not x or not w[j]:
                continue
            carry = ((i % s + j % s) // s) if carry_on else 0
            z = 1 << (1 + len(w) + k)
            if i == j:
                if x == 2:
                    constraints[k].append(z | (1 ^ carry))
            else:
                assert x == w[j] == 1
                constraints[k].append(z | (1 << (1 + i)) | (1 << (1 + j)) | carry)
    assert all(constraints.values())
    for t in range(len(constraints) + 1):
        for omit in combinations(constraints, t):
            if consistent(row for k, rows in constraints.items() if k not in omit for row in rows):
                return t
    raise AssertionError("empty system inconsistent")


def small_groups():
    """Compare direct enumeration, fibre reconstruction and both height algorithms."""
    groups = all_groups(12)
    expected = {(n,) for n in range(2, 13)} | {(2, 2), (2, 4), (2, 2, 2), (3, 3), (2, 6)}
    assert set(groups) == expected
    tested = tight = cases = systems = 0
    for mods in groups:
        G = Group(mods)
        n = G.n
        p = divisors(mods[-1])[1]
        s = mods[-1] // p
        Q = Group(mods[:-1] + (s,))
        bounds = {}
        for w in product(range(p + 1), repeat=Q.n):
            m = sum(w)
            if not m:
                continue
            # Maxima computed by output (subtraction) and by input (addition).
            b, u = profile(Q.add, w, p)
            assert buckets(Q, p, w) == (list(b), list(u))
            rows = split_intervals(Q.add, w, p)
            assert rows == [set(range(t)) for t in u]
            assert sum(u) >= mu(n, m) and sum(b) >= mu(n, m) - 2
            tested += 1
            tight += sum(b) == mu(n, m) - 2
            bounds[w] = b, u

        attained = [n + 1] * (n + 1)
        hist = {}
        for A in subsets(n):
            cases += 1
            S, T = sums(G.add, A)
            m = len(A)
            assert S == G.S(A) and T == G.sums(A, A)
            attained[m] = min(attained[m], len(T))
            assert len(S) >= mu(n, m) - 2 and len(T) >= mu(n, m)
            if n % 2 and S != T:
                assert len(S) >= 2 * m - 3
            # Compute weights in tuple coordinates, then reconstruct by
            # arithmetic on the flat indices, including the carry.
            X = [set() for _ in Q.elements]
            for a in A:
                row = G.elements[a]
                t, rem = divmod(row[-1], s)
                i = Q.index[row[:-1] + (rem,)]
                X[i].add(t)
                assert G.index[Q.elements[i][:-1] + (rem + s * t,)] == a
            w = tuple(map(len, X))
            assert reconstruct(mods, p, A, S, Q.add, *bounds[w], hist) == w
        assert attained[1:] == [mu(n, m) for m in range(1, n + 1)]
        if p == 2:
            assert set(hist) == set(bounds)
            for w, costs in hist.items():
                assert sum(costs.values()) == pow(2, w.count(1))
                assert min(costs) == binary_minimum(Q.add, w, bounds[w][0], s)
                systems += 1
    assert (len(groups), tested, tight, cases, systems) == (16, 2134, 138, 13308, 1982)
    return dict(
        groups=len(groups), profiles=tested, tight=tight, subsets=cases, binary_systems=systems
    )


def cyclic(n, A):
    S = {(a + b) % n for a, b in combinations(A, 2)}
    U = {(a + b) % n for a, b in product(A, repeat=2)}
    return len(S), len(U), mu(n, len(A))


def falsifiers():
    """Counterexamples to same-set, matching and independent-coset estimates."""
    assert cyclic(7, [0, 1, 2]) == (3, 5, 5)
    assert cyclic(7, [0, 1, 3]) == (3, 6, 5)
    assert cyclic(6, [0, 2, 3, 5]) == (4, 6, 6)
    G = Group((7,))
    X = {0, 1, 3}
    left, right = X | G.sums(X, {1}), X & G.sums(X, {6})
    assert left == set(range(5)) and right == {0}
    assert G.sums(X, X) - G.S(X) == {0, 2, 6}
    assert G.sums(left, right) - G.S(X) == {0, 2}
    Q = Group((3,))
    assert not Q.S({1}) and Q.sums({1}, {1}) == {2}
    assert [buckets(Q, 3, [i, 0, 0])[0][0] for i in (1, 2)] == [0, 1]
    assert buckets(Q, 3, [3, 3, 0])[0][1] == 3
    H = Group((2, 2))
    assert H.S(H.all) == H.all - {0}
    A = {37 * i for i in range(12)} | {1 + 37 * i for i in (0, 1, 4, 5, 6, 9, 10)}
    assert len(A) == 19 and cyclic(444, A) == (34, 36, 36)
    hist = []
    for mods in ((4, 2), (8,)):
        G = Group(mods)
        counts = Counter()
        for bits in product(range(2), repeat=4):
            A = [G.index[(j, b)] if len(mods) == 2 else j + 4 * b for j, b in enumerate(bits)]
            output = G.S(A)
            reconstructed = {
                ((i + j) % 4, (bits[i] + bits[j] + (len(mods) == 1) * ((i + j) // 4)) % 2)
                for i, j in combinations(range(4), 2)
            }
            assert reconstructed == {
                (a // 2, a % 2) if len(mods) == 2 else (a % 4, a // 4) for a in output
            }
            counts[len(output)] += 1
        hist.append(dict(counts))
    assert hist == [{4: 8, 6: 8}, {5: 16}]

    for n, X, Y, K in [
        (12, (0, 1, 4, 5, 9), (0, 1, 4, 5, 9), (0, 2, 8)),
        (13, (0, 1, 2, 6, 8, 9), (0, 1, 2, 3, 6, 8, 9, 10), (0, 5, 7)),
        (14, (0, 1, 6, 9, 10, 11), (0, 1, 2, 6, 7, 9, 10, 11, 12), (0, 5, 13)),
        (15, (0, 1, 5, 6, 11), (0, 1, 5, 6, 11), (0, 2, 10)),
    ]:
        reps = [(a, b, (a + b) % n) for a in X for b in Y]
        hit = [(a, b, k) for a, b, k in reps if k in K]
        assert sum(k == 0 for a, b, k in reps) == 1
        assert {k for a, b, k in hit} == set(K)
        assert len({a for a, b, k in hit}) == len(hit) == len({b for a, b, k in hit})
        assert len({k for a, b, k in reps} - set(K)) < len(X) + len(Y) - 3
    assert (ordinary(10, 4, 2), mu(10, 4), mu(20, 6)) == (4, 5, 10)
    H = Group((10,))
    B, C = {0, 1, 5, 6}, {0, 5}
    assert len(H.sums(B, C)) == 4 and len(H.S(B)) == 4
    assert cyclic(20, [2 * x for x in B] + [1 + 2 * x for x in C]) == (8, 10, 10)
    Q = Group((3, 3))
    for w, periods in [
        ((5, 0, 0, 0, 0, 1, 2, 0, 3), [3, 1]),
        ((5, 0, 0, 0, 0, 2, 3, 0, 5), [1, 3]),
    ]:
        X = {i for i in Q.all if w[i]}
        assert [len(Q.period(Q.sums(X, {i for i in X if w[i] >= j}))) for j in (3, 5)] == periods
        odd_audit(Q, 5, w, Counter())
    return hist


def example_checks():
    for A, expected in (([0, 1, 2], (3, 5, 5)), ([0, 1, 3], (3, 6, 5))):
        S, T = sums(table((7,)), A)
        assert (len(S), len(T), mu(7, 3)) == expected
    M = set(range(7)) - S
    E = {x for x in A if (2 * x) % 7 in M}
    assert E == set(A) == ({(z - x) % 7 for z in M for x in A} & set(A))
    shifted = {(x + 1) % 7 for x in A}
    I = set(A) & shifted
    V = {(x - 1) % 7 for x in set(A) | shifted}
    assert I == {1} and {0, 2} <= {(x + y) % 7 for x in I for y in V} <= T
    assert len(sums(table((2, 2)), range(4))[0]) == 3 < 2 * 4 - 3
    C = {0, 1, 4, 5, 6, 9, 10}
    A = sorted({37 * i for i in range(12)} | {1 + 37 * i for i in C})
    S = {(x + y) % 444 for x, y in combinations(A, 2)}
    T = {(x + y) % 444 for x in A for y in A}
    assert len(A) == 19 and (len(S), len(T), mu(444, 19)) == (34, 36, 36)
    assert [sum(x % 37 == i for x in S) for i in range(3)] == [12, 12, 10]
    assert [sum(x % 37 == i for x in T) for i in range(3)] == [12, 12, 12]
    assert {(x % 444) // 37 for x in S if x % 37 == 2} == set(range(12)) - {0, 8}
    assert opt(444, 19, 19) == (36, {4, 12})
    assert 444 % 36 and min(mu(444, 19), 2 * 19 - 3) == 35
    for p in (2, 3, 37):
        q = 444 // p
        add = table((q,))
        w = tuple(sum(x % q == k for x in A) for k in range(q))
        b, u = profile(add, w, p)
        assert reconstruct((444,), p, A, S, add, b, u) == w
        assert split_intervals(add, w, p) == [set(range(t)) for t in u]
    add = table((4,))
    w = (1,) * 4
    b, u = profile(add, w, 2)
    assert b == u == (1,) * 4
    counts = []
    for carry in (0, 1):
        sizes = Counter()
        for bits in product(range(2), repeat=4):
            rows = [set() for _ in range(4)]
            for i, j in combinations(range(4), 2):
                rows[(i + j) % 4].add(bits[i] ^ bits[j] ^ (carry * ((i + j) // 4)))
            parity = sum(bits) % 2
            assert (len(rows[1]) == 1) == (parity == carry)
            assert (len(rows[3]) == 1) == (parity == 0)
            sizes[sum(map(len, rows))] += 1
        assert min(sizes) - 4 == binary_minimum(add, w, b, 4, bool(carry))
        counts.append(dict(sizes))
    assert counts == [{4: 8, 6: 8}, {5: 16}]
    # Dropping the common subgroup in separate ordinary level estimates.
    v, D1 = opt(40, 16, 16)
    t, D2 = opt(40, 16, 8)
    assert not D1 & D2
    assert (v, t, mu(80, 24)) == (20, 16, 40)
    assert v + t < mu(80, 24) - 2
    assert (mu(10, 4), opt(10, 4, 2)[0], mu(20, 6)) == (5, 4, 10)
    # The alternative index-three calculation with fibres (6,3,3).
    weights = (6, 3, 3)
    rows = [0] * 3
    for i, x in enumerate(weights):
        for j, y in enumerate(weights):
            v = min(mu(21, x), 2 * x - 3) if i == j else opt(21, x, y)[0]
            rows[(i + j) % 3] = max(rows[(i + j) % 3], v)
    assert rows == [7, 6, 6] and mu(63, 12) == 21
    return dict(lifts=counts, cyclic444=[len(A), len(S), len(T), mu(444, len(A))])


def level_data(Q, X, Y, U, f):
    """Measure the period and holes of a proper sub-sum X+Y of U=X+X."""
    V = Q.sums(X, Y)
    assert V < U
    D = Q.period(V)
    d = len(D)
    l = len(Q.cosets(Y, D))
    c = len(Q.cosets(X, D)) - l
    a, b = (l + c) * d - len(X), l * d - len(Y)
    g = len(Q.cosets(U - V, D))
    assert c >= 1 and len(V) >= (2 * l + c - 1) * d
    assert f - 2 * len(Y) >= len(V) - 2 * len(Y) >= (c - 1) * d + 2 * b
    assert len(U - V) >= g * (d - a)
    assert 2 * len(X) - len(U) <= (c + 1 - g) * d + (g - 2) * a
    return V, D, d, l, c, a, b, g


def odd_audit(Q, p, w, counts):
    """Check each applicable level estimate, including the one-coset descent."""
    n = p * Q.n
    m = sum(w)
    bs, us = buckets(Q, p, w)
    assert sum(us) >= mu(n, m) and sum(bs) >= mu(n, m) - 2, (Q.mods, p, w)
    counts["profiles"] += 1
    counts["tight"] += sum(bs) == mu(n, m) - 2
    r = max(w)
    Xs = [{i for i, v in enumerate(w) if v >= j} for j in range(p + 1)]
    fs = [sum(v >= j for v in bs) for j in range(p + 1)]
    X, Y = Xs[1], Xs[2]
    x, y = len(X), len(Y)
    U = Q.sums(X, X)
    t = 2 * x - len(U)
    L = min(bs[k] for k in U)
    E = 2 * m - sum(bs)
    assert E == sum(2 * len(Xs[j]) - fs[j] for j in range(1, p + 1))
    if r == 1:
        assert sum(bs) == len(Q.S(X))
        return
    if L == p:
        assert sum(bs) == p * len(U) >= p * mu(Q.n, x) >= mu(n, m)
        return
    V2 = Q.sums(X, Y)
    z0 = {i for i in X if bs[Q.add[i][i]] == 0}
    z = {i for i in Y if bs[Q.add[i][i]] < 2}
    assert len(z0) == len(U) - fs[1] and len(z) == len(V2) - fs[2]
    assert len(V2) <= fs[1] and len(z0) <= x - y
    if z:
        assert len(V2) >= x + y - 1 and all(w[i] == 2 for i in z)
    if z0:
        assert t <= 1 and all(w[i] == 1 for i in z0)
    if r == 2:
        assert fs[3] >= len(Q.S(Y))
        if len(V2) >= x + y - 1:
            assert E <= 3
        else:
            d = len(Q.period(V2))
            l = len(Q.cosets(Y, Q.period(V2)))
            assert not z
            if l >= 2:
                assert E <= 1
            else:
                assert sum(bs) >= 2 * len(V2) + mu(d, y) - 2
        return
    dx = [fs[j] - 2 * len(Xs[j]) for j in range(p + 1)]
    levels = {}
    for j in range(max(3, L + 1), r + 1):
        levels[j] = level_data(Q, X, Xs[j], U, fs[j])
        assert dx[j] >= 0
    if r < p:
        assert fs[r + 1] >= len(Xs[r]) - 1
    J = len(Xs[r]) - 1 if r < p else 0
    if L >= 2:
        counts["middle"] += L < r
        counts["dense"] += L >= r
        for k in U:
            if bs[k] != L:
                continue
            P = {i for i in X if Q.sub[i][k] in X}
            rho = len(P)
            assert rho >= t and max(w[i] for i in P) <= L
            assert 2 * sum(min(v, L) for v in w) <= 2 * L * (x - rho) + (L + 1) * rho + 2
            assert E <= t + 2 - (L - 1) * (rho - t) - sum(dx[L + 1 : r + 1]) - sum(
                fs[max(L, r) + 1 :]
            )
        if L >= r and E >= 4:
            H = Q.period(U)
            h = len(H)
            assert x <= h and len(U) == h
            if L % 2:
                assert 2 * m <= (L + 1) * h
            else:
                Z = Xs[L // 2 + 1]
                assert m <= (L // 2) * h + len(Z)
                assert sum(bs) >= L * h + len(Q.S(Z))
    else:
        E2 = 2 * (x + y) - fs[1] - fs[2]
        assert E == E2 - sum(dx[3 : r + 1]) - sum(fs[r + 1 :])
        if z:
            counts["two_loss"] += 1
            assert E2 <= min(2 + len(z), t + 1 + len(z) - (x - y - len(z0)))
            V, D, d, l, c, a, b, g = levels[3]
            assert dx[3] >= (c - 1) * d + 2 * b + len(z) - g
            if g >= 2 and a < d:
                assert E <= 3
            if g == c == 1:
                assert E2 - dx[3] <= d - a + 2
                if r > 3 and levels[r][4] >= 2:
                    assert dx[r] >= d - a and E <= 3
        else:
            assert V2 < U and E2 <= t + len(z0)
            counts["one_loss"] += bool(z0)
        if (z or z0) and E >= 4:
            V, D, d, l, c, a, b, g = levels[r]
            assert c == 1 and r == p and g == 1 and a + b <= d - 2
    if r > L and E >= 4:
        V, D, d, l, c, a, b, g = levels[r]
        assert r == p and g == 1 and a + b <= d - 2
        assert all(bs[k] == p for k in V)
        if E <= t + 2 - dx[r] - J:
            assert len(V) == (2 * l + c - 1) * d
        else:
            assert c == 1
        Abar, Bbar = Q.cosets(X, D), Q.cosets(Xs[r], D)
        R = Abar - Bbar
        k = min(U, key=lambda k: bs[k])
        assert Q.cosets({Q.sub[i][k] for i in R}, D) == R
        fixed = [i for i in R if Q.sub[Q.add[i][i]][k] in D]
        assert len(fixed) == c % 2
        base = (l + c // 2) * p * d
        if not fixed:
            assert m <= base and sum(bs) >= p * len(V) >= mu(n, m)
        else:
            W = Q.sums(fixed, D)
            v = sum(w[i] for i in W)
            assert m <= base + v
            assert sum(bs[k] for k in U - V) >= mu(p * d, v) - 2
            assert sum(bs) >= 2 * base + mu(p * d, v) - 2 >= mu(n, m) - 2
        counts["descent"] += 1


def odd_checks():
    counts = Counter()
    for p, mods in [
        (3, (3,)),
        (3, (5,)),
        (3, (7,)),
        (3, (9,)),
        (3, (3, 3)),
        (5, (5,)),
        (7, (5,)),
        (11, (3,)),
    ]:
        Q = Group(mods)
        # Translation lets a maximum occur at index zero. Keep ties.
        for top in range(1, p + 1):
            for tail in product(range(top + 1), repeat=Q.n - 1):
                odd_audit(Q, p, (top,) + tail, counts)
    for mods in [(15,), (3, 5), (5, 5), (3, 3, 3)]:
        Q = Group(mods)
        label = [i % 3 if len(mods) == 1 else row[0] for i, row in enumerate(Q.elements)]
        h = label.count(0)
        for p in (3, 5, 7):
            for low in range(1, (p + 1) // 2):
                w = tuple(p if j == 0 else low if j == 1 else 0 for j in label)
                bs, us = buckets(Q, p, w)
                assert sum(bs) == sum(us) == (2 * p + 2 * low - 1) * h
                assert 2 * sum(w) - sum(bs) == h
                before = counts["descent"]
                odd_audit(Q, p, w, counts)
                assert counts["descent"] == before + 1
    # Exercise the comparison of two nested levels and nontrivial periods.
    for p in (5, 7):
        Q = Group((3, 5))
        for a, b, c, e, f in product(
            range(1, p + 1), range(p + 1), range(p + 1), (0, 1, 2), (0, 1, 2)
        ):
            w = (p, a, a, a, a, b, b, c, c, f, e, 0, 0, 0, 0)
            odd_audit(Q, p, w, counts)
    return dict(counts)


def check_split(H, B, C, counts):
    """Check an index-two split using the stabilizer of the cross sum."""
    if len(B) < len(C):
        B, C = C, B
    x, y = len(B), len(C)
    h = H.n
    m = x + y
    vset = H.sums(B, C)
    v = len(vset)
    assert v + len(H.S(B)) >= mu(2 * h, m) - 2
    if not y or v >= mu(h, x) or v >= m - 1:
        counts["direct"] += 1
        return
    D = H.period(vset)
    d = len(D)
    P, R = H.cosets(B, D), H.cosets(C, D)
    r, s = len(P), len(R)
    c = m - v
    assert v == (r + s - 1) * d and 2 <= c <= d
    assert mu(h // d, r) >= r + s
    U, S = H.cosets(H.sums(P, P), D), H.cosets(H.S(P), D)
    sums = H.S(B)
    assert len(U) >= r + s and len(S) >= r + s - 2 and H.sums(S, D) <= sums
    assert len(sums) >= v + mu(d, c) - 2
    assert 2 * v + mu(d, c) >= mu(2 * h, m)
    needed = max(0, r + s - len(S))
    counts["additional_" + str(needed)] += 1
    extra = []
    for k in sorted(U - S)[:needed]:
        out = H.sums({k}, D)
        i = next(i for i in P if H.add[i][i] in out)
        part = set(B) & H.sums({i}, D)
        assert len(part) >= c and H.S(part) <= out
        extra.append(part)
    if needed == 2:
        assert len(extra[0]) + len(extra[1]) >= d + c
        assert not (H.S(extra[0]) & H.S(extra[1]))
        assert sum(len(H.S(part)) for part in extra) >= d + mu(d, c) - 2


def even_checks():
    counts = Counter()
    # All pairs, including an empty smaller side.
    for mods in [()] + all_groups(8):
        H = Group(mods)
        sets = [()] + list(subsets(H.n))
        for i, B in enumerate(sets):
            for C in sets[: i + 1]:
                if B or C:
                    check_split(H, B, C, counts)
    for mods in [(10,), (20,), (21,), (25,), (30,), (2, 10), (3, 9), (2, 2, 5)]:
        H = Group(mods)
        # Select the last factor with at least five residues as the quotient.
        q = next(d for d in (5, 7, 9) if mods[-1] % d == 0)
        fibres = [{i for i, row in enumerate(H.elements) if row[-1] % q == j} for j in range(q)]
        for r in range(2, q // 2 + 2):
            for s in range(1, r + 1):
                for I in combinations(range(1, q), r - 1):
                    B = set.union(*(fibres[j] for j in (0,) + I))
                    C = set.union(*fibres[:s])
                    for loss in [set(), {0}, set(sorted(fibres[0])[: len(fibres[0]) // 2])]:
                        check_split(H, B - loss, C, counts)
    assert counts["additional_2"] > 0
    # Minima at each size suffice to test all pairs in the two-fibre lemma.
    pairs = sets_checked = 0
    for mods in [()] + all_groups(14):
        H = Group(mods)
        d = H.n
        best = [d + 1] * (d + 1)
        attained = [d + 1] * (d + 1)
        for B in subsets(d):
            j = len(B)
            best[j] = min(best[j], len(H.S(B)))
            attained[j] = min(attained[j], len(H.sums(B, B)))
            sets_checked += 1
        for j in range(1, d + 1):
            assert attained[j] == mu(d, j) and best[j] >= attained[j] - 2
            if len(divisors(d)) == 2:
                assert best[j] == max(0, min(d, 2 * j - 3))
        for i in range(1, d + 1):
            for j in range(d + 1 - i, d + 1):
                assert best[i] + best[j] >= d + mu(d, i + j - d) - 2
                pairs += 1
    counts["dense_size_pairs"] = pairs
    counts["subsets_through_14"] = sets_checked
    return dict(counts)


def check_arithmetic():
    for n in range(1, 121):
        for d in divisors(n):
            for b in range(0, n, d):
                for v in range(1, d + 1):
                    assert mu(n, b + v) <= 2 * b + mu(d, v)
        for x in range(1, n + 1):
            assert mu(2 * n, 2 * x) <= 2 * mu(n, x)
        if len(divisors(n)) == 2:
            for u in range(2, n + 1):
                if 2 * u - 3 < n:
                    coeff = comb(2 * u - 4, u - 2) - comb(2 * u - 4, u - 1)
                    assert coeff * (u - 1) == comb(2 * u - 4, u - 2) and coeff % n
    # A torsion-plus-free finite model. Verify both images and the minimizing divisors.
    A = [(0, -3, 2), (1, 1, -1), (3, 1, -1), (5, -2, 2), (2, 3, 0)]
    for p in (17, 19):

        def add(x, y, reduce):
            v = (x[1] + y[1], x[2] + y[2])
            return ((x[0] + y[0]) % 6,) + (tuple(i % p for i in v) if reduce else v)

        for pairs in [list(product(A, repeat=2)), list(combinations(A, 2))]:
            assert len({add(x, y, False) for x, y in pairs}) == len(
                {add(x, y, True) for x, y in pairs}
            )
        assert mu(6 * p * p, len(A)) == mu(6, len(A))


def weight_checks():
    """Test the stronger bound 2m-3 on profiles with a visible diagonal loss."""
    # Exhaust the weights with a strict loss at 0 (translate a lost diagonal).
    cases = Counter()
    for p, mods in (
        (3, (3,)),
        (3, (5,)),
        (3, (7,)),
        (3, (9,)),
        (3, (3, 3)),
        (5, (5,)),
        (5, (7,)),
        (7, (3,)),
        (7, (5,)),
    ):
        add = table(mods)
        q = len(add)
        neg = [row.index(0) for row in add]
        pair_indices = [(i, neg[i]) for i in range(q) if i < neg[i]]
        for r in range(1, (p + 3) // 2):
            pairs = [
                (a, b)
                for a in range(p + 1)
                for b in range(p + 1)
                if not (a and b) or a + b <= 2 * r - 1
            ]
            for values in product(pairs, repeat=len(pair_indices)):
                w = [r] + [0] * (q - 1)
                for (i, j), (a, b) in zip(pair_indices, values):
                    w[i], w[j] = a, b
                b, u = profile(add, w, p)
                assert u[0] == 2 * r - 1 > b[0]
                x = [sum(a >= t for a in w) for t in range(p + 1)]
                y = [sum(a >= t for a in b) for t in range(p + 1)]
                assert sum(b) == sum(y[1:]) >= 2 * sum(w) - 3
                assert sum(w) == sum(x[1:])
                assert all(y[t] >= 2 * x[t] for t in range(max(3, 2 * r), p + 1))
                assert y[2 * r - 1] >= 2 * x[r] - 3
                if r == 1:
                    assert y[2] >= 2 * x[2] - 1
                    assert y[1] + y[2] >= 2 * (x[1] + x[2]) - 3
                    if x[1] > x[2] + 1:
                        assert y[2] >= 2 * x[2]
                    else:
                        assert y[1] >= 2 * x[1] - 2
                    cases["r1"] += 1
                else:
                    for t in range(1, r):
                        z = x[t] + x[2 * r - t]
                        assert y[2 * t - 1] >= z
                        assert y[2 * t] >= z - int(t == r - 1 and b[0] < 2 * t)
                    if b[0] < 2 * r - 2:
                        if x[r] >= x[r + 1] + 2:
                            assert y[2 * r - 3] >= x[r - 1] + x[r] - 1
                            cases["lower_recovery"] += 1
                        else:
                            assert y[2 * r - 1] >= 2 * x[r] - 2
                            cases["middle_recovery"] += 1
                    else:
                        cases["no_exception"] += 1
    assert len(cases) == 4
    return dict(cases)


def normalized_checks():
    # Each normalized set with 0 missing picks at most one point per opposite pair.
    count = 0
    for mods in [(n,) for n in range(1, 22, 2)] + [(3, 3)]:
        add = table(mods)
        choices = [(0, i, row.index(0)) for i, row in enumerate(add) if i < row.index(0)]
        for picks in product(*choices):
            A = [0] + [i for i in picks if i]
            S = {add[i][j] for i, j in combinations(A, 2)}
            assert 0 not in S and len(S) >= 2 * len(A) - 3
            count += 1
    # Mixed sums with an input containing zero but no nonzero opposite pair.
    checks = 0
    for mods, p in (((15,), 3),):
        add = table(mods)
        h = len(add) // p
        r = 1
        for nu in range(1, p - r + 1):
            for a in range((h - 4) // 2 + 1):
                for b in range((h - 4) // 2 - a + 1):
                    if h * nu - b <= 0:
                        continue
                    centers = [
                        C
                        for C in combinations(range(len(add)), h * r - a)
                        if 0 in C
                        and len({x % h for x in C}) >= h - a
                        and not any(add[i][j] == 0 for i, j in combinations(C, 2))
                    ]
                    for E in combinations(range(len(add)), h * nu - b):
                        if len({x % h for x in E}) < h - b:
                            continue
                        for C in centers:
                            assert (
                                len({add[i][j] for i in C for j in E})
                                >= h * (r + nu) - 2 * (a + b) - 1
                            )
                            checks += 1
    assert checks
    return count, checks


def periodic_checks():
    # Construct W with periodic W-W covered by B, -B and zero.
    # Find distinct pairs in three cosets giving compatible output indices.
    count = 0
    for h in (5, 7, 9, 11):
        for a in (1, 2, 3):
            q = h * (2 * a + 1)
            J = set(range(0, q, 2 * a + 1))
            C = {j + a for j in J}
            win = {j + t for j in J for t in range(1, a + 1)}
            outer = {(-j - t) % q for j in J for t in range(1, a)}
            nonzero = sorted(i for i in J if 0 < i < q - i)
            for signs in product((-1, 1), repeat=len(nonzero)):
                B = outer | {(i * s) % q for i, s in zip(nonzero, signs)}
                F = set(range(q)) - B
                Z = win | B | {0}
                W = (F & Z) - {0}
                if q == 15 and B == {3, 6}:
                    assert W == {1, 4, 7, 10, 13}
                assert len(Z) >= 2 * len(B) + 4
                diff = {(u - v) % q for u in W for v in W}
                assert diff <= B | {(-i) % q for i in B} | {0}
                assert {j for j in range(q) if all((j + t) % q in diff for t in diff)} == J
                assert not C & diff and not J & W
                reps = [(u, v) for u, v in combinations(F & J, 2) if (u + v) % q in Z]
                assert reps and all(u and v for u, v in reps)
                for u, v in reps:
                    ks = [
                        k
                        for k in C
                        if k in W and (k + v) % q in W and (k - u) % q in F and (u - k) % q in F
                    ]
                    assert len(ks) >= 5
                    for k in ks:
                        assert (k - u) % q != u and k != v and (u - k) % q != (k + v) % q
                        assert (u - k + k + v) % q == (u + v) % q
                count += 1
    return count


def exceptional_checks():
    # For full indices d, 2d and -d, test the cover by translates
    # of the exceptional set B. Track the two possible half-indices.
    kinds = Counter()
    for mods in [(n,) for n in (3, 5, 7, 9, 11, 13, 15)] + [(3, 3)]:
        add = table(mods)
        q = len(add)
        G = set(range(q))
        neg = [row.index(0) for row in add]
        double = [row[i] for i, row in enumerate(add)]
        for d in range(1, q):
            d2 = double[d]
            d3 = add[d2][d]
            x, v = double.index(d), double.index(d3)
            for b in range((q - 4) // 2 + 1):
                for tup in combinations(G - {d, d2, neg[d]}, b):
                    B = set(tup)
                    F = G - B
                    U = (
                        B
                        | {add[i][d] for i in B}
                        | ({add[d][neg[i]] for i in B} & {add[d2][neg[i]] for i in B})
                    )
                    assert len(U) <= 2 * b
                    special = {0, d, d2}
                    extras = set()
                    for y in G - U - special:
                        assert y in F and add[y][neg[d]] in F
                        first = add[d][neg[y]] in F and double[y] != d
                        second = add[d2][neg[y]] in F and double[y] != d3
                        if second:
                            i, j = add[y][neg[d]], add[d2][neg[y]]
                            assert y != j and i != j and i != d
                            assert (add[y][j], add[i][j], add[d][i]) == (d2, d, y)
                        if not first and not second:
                            extras.add(y)
                    assert len(extras) <= 1
                    if d3 == 0:
                        assert not extras
                        kinds["order_three"] += 1
                    if len(U | special | extras) >= 2 * b + 4:
                        Z = U | special | extras
                        assert 0 in F and {x, v} <= Z and x in F and add[d3][d2] != 0
                        if extras == {x}:
                            assert neg[x] in F and v in B
                            assert add[d][neg[x]] == x and add[d2][neg[x]] == v
                            assert d != neg[x] and d2 != neg[x]
                            kinds["first_equality"] += 1
                        else:
                            assert extras == {v} and v in F and neg[x] in B
                            assert add[v][neg[d]] == x and add[x][d] == v
                            assert v != neg[d] and x != d
                            kinds["second_equality"] += 1
                    kinds["patterns"] += 1
    assert len(kinds) == 4
    return dict(kinds)


def bitcount(mask):
    return bin(mask).count("1")


def members(mask):
    while mask:
        t = mask & -mask
        yield t.bit_length() - 1
        mask ^= t


def mask_checks():
    """Independently test the split using bit masks and the threshold 2|X+Y| < M."""
    counts = Counter()
    groups = [(n,) for n in range(1, 11)] + [(2, 2), (2, 4), (2, 2, 2), (3, 3)]
    for mods in groups:
        add = table(mods)
        q = len(add)
        masks = range(1, 1 << q)
        size = list(map(bitcount, range(1 << q)))
        shifts = [[0] * (1 << q) for i in range(q)]
        restricted = [0] * (1 << q)
        min_size = [q + 1] * (q + 1)
        parent = [x & (x - 1) for x in range(1 << q)]
        pick = [(x & -x).bit_length() - 1 for x in range(1 << q)]
        ordered = sorted(masks, key=size.__getitem__)
        for A in masks:
            i, B = pick[A], parent[A]
            for j in range(q):
                shifts[j][A] = shifts[j][B] | (1 << add[i][j])
            restricted[A] = restricted[B] | shifts[i][B]
            x = size[A]
            min_size[x] = min(min_size[x], size[restricted[A]])
        # Test every admissible excess in the two-fibre lemma.
        for x in range(1, q + 1):
            for y in range(q - x + 1, q + 1):
                for r in range(1, x + y - q + 1):
                    assert min_size[x] + min_size[y] >= q + mu(q, r) - 2
                    counts["density_sizes"] += 1
        target = [0] + [mu(2 * q, m) for m in range(1, 2 * q + 1)]
        periods = {}
        for X in masks:
            x = size[X]
            sx = size[restricted[X]]
            assert sx >= target[x] - 2
            products = [0] * (1 << q)
            for Y in ordered:
                y = size[Y]
                if y > x:
                    break
                T = products[Y] = products[parent[Y]] | shifts[pick[Y]][X]
                t = size[T]
                M = target[x + y]
                counts["cross_pairs"] += 1
                assert M <= 2 * mu(q, x) and sx + t >= M - 2
                if 2 * t >= M:
                    continue
                counts["small_cross"] += 1
                if T not in periods:
                    periods[T] = sum(1 << i for i in range(q) if shifts[i][T] == T)
                K = periods[T]
                h = size[K]
                cosets = {shifts[i][K] for i in members(X)}
                a = len(cosets)
                b = len({shifts[i][K] for i in members(Y)})
                delta = (a + b) * h - x - y
                assert t == (a + b - 1) * h and 0 <= delta < h
                assert (a + b) % 2 == 1 and a > b
                assert mu(q // h, a) >= a + b
                full = {
                    shifts[add[i][j]][K]
                    for i, j in combinations(members(X), 2)
                    if shifts[i][K] != shifts[j][K]
                }
                assert len(full) >= a + b - 2
                assert all(C & restricted[X] == C for C in full)
                assert M <= 2 * t + mu(h, h - delta)
                assert sx >= t + mu(h, h - delta) - 2
                if h > 1:
                    counts["nontrivial_period"] += 1
                if mu(q, x) + opt(q, x, y)[0] < M:
                    counts["independent_bounds_fail"] += 1
    assert counts["nontrivial_period"] and counts["independent_bounds_fail"]
    return dict(counts)


def progression_checks():
    count = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for r in range(1, (p + 1) // 2):
            half = (p + 1) // 2
            for step in range(1, p):
                D = {(step * (i - (r - 1) * half)) % p for i in range(r)}
                T = {(x + y) % p for x in D for y in D}
                assert len(T) == 2 * r - 1 and {(-x) % p for x in D} == D
                assert {g for g in range(p) if all((x + g) % p in T for x in D)} == D
                if r >= 2:
                    for R in (D, T):
                        assert {
                            g
                            for g in range(1, p)
                            if sum((x + g) % p in R for x in R) == len(R) - 1
                        } == {step, p - step}
                count += 1
    # Modular projection of a set with torsion and two free coordinates.
    A = {(1, -4, 5), (0, 4, 2), (1, 3, -2), (0, 0, 0), (1, -1, 5)}

    def add(x, y):
        return ((x[0] + y[0]) % 2, x[1] + y[1], x[2] + y[2])

    T = {add(x, y) for x in A for y in A}
    p = 19
    assert p > max(
        2 * len(A), 2, *(abs(x[j] - y[j]) for U in (A, T) for x in U for y in U for j in (1, 2))
    )
    for U in (A, T, {add(x, y) for x, y in combinations(A, 2)}):
        assert len(U) == len({(a, b % p, c % p) for a, b, c in U})
    assert mu(2 * p * p, len(A)) == min(d * (2 * ((len(A) - 1) // d) + 1) for d in (1, 2))
    return count


def sharp_and_symbolic():
    # Intervals ending at zero have 2m-3 restricted sums. Check the
    # three minimal output fibres when all weights are equal.
    sharp = 0
    for p, q in ((3, 5), (3, 9), (5, 5), (5, 7), (7, 7), (7, 11)):
        for r in range(1, (p + 1) // 2):
            n = p * q
            A = [i % n for i in range(1 - r * q, 1)]
            S, T = sums(table((n,)), A)
            assert 0 not in S and (len(S), len(T)) == (2 * len(A) - 3, 2 * len(A) - 1)
            w = tuple(sum(i % q == k for i in A) for k in range(q))
            b, u = profile(table((q,)), w, p)
            assert w == (r,) * q and b == u == (2 * r - 1,) * q
            assert {k for k in range(q) if sum(i % q == k for i in S) == b[k]} == {0, 1, 2}
            assert reconstruct((n,), p, A, S, table((q,)), b, u) == w
            sharp += 1

    # Integer linear combinations of the centre equations, valid in every
    # abelian group. A lower-case letter denotes an f, an upper-case a g.
    def linear(*terms):
        out = Counter()
        for sign, names in terms:
            for name in names:
                out[name] += sign
        return {letter: x for letter, x in out.items() if x}

    # For g_l=f_k+f_t and g_k=f_l+f_{-t} (s denotes -t), with E,F
    # standing for e_k,e_l. Cancel the g columns using their definitions.
    assert linear((1, "LK"), (-1, "ktls"), (1, "EFkl"), (-1, "KL")) == linear(
        (1, "EF"), (-1, "ts")
    )
    # Use y, i=y-d, j=2d-y, B=d, C=2d at the outputs.
    assert linear((1, "CijY"), (-1, "yjBdi")) == linear((1, "CY"), (-1, "Byd"))
    # Substitute B=f_{-d}+f_{2d}=e+c. The result is e+d=e_y+e_{2d}.
    assert linear((1, "CY"), (-1, "Byd"), (1, "B"), (-1, "ec")) == linear((1, "YC"), (-1, "yced"))
    # Normalized exceptional equalities at the two half indices.
    # Use (a+b-c-w) - (a-b-w) - (b-e-c) to recover b+e.
    assert linear((1, "ab"), (-1, "cw"), (-1, "a"), (1, "bw"), (-1, "b"), (1, "ec")) == linear(
        (1, "be")
    )
    assert linear((1, "ab"), (-1, "v"), (1, "v"), (1, "e"), (-1, "a")) == linear((1, "be"))
    # Here M,N are k and k+v at the outputs, i=k-u, j=u-k,
    # and l=k+v at the input. The relation is e_k+e_l=f_i+f_j.
    assert linear((1, "MNuv"), (-1, "iukvjl")) == linear((1, "MN"), (-1, "klij"))
    return sharp


def scan_profiles():
    # Bounded search on abstract weights, including even orders.
    tests = []
    for p in (2, 3, 5, 7, 11):
        for q in range(3, 15):
            if pow(p + 1, q - 1) > 2500000:
                break
            tests.append((p, (q,)))
    tests.extend(
        [
            (2, (2, 2, 3)),
            (2, (2, 6)),
            (2, (2, 2, 2)),
            (2, (3, 3)),
            (3, (2, 4)),
            (3, (3, 3)),
            (5, (2, 2, 2)),
        ]
    )
    total = danger = tied = 0
    for p, mods in tests:
        Q = Group(mods)
        q, n = Q.n, Q.n * p
        prices = [None] + [mu(n, m) for m in range(1, n + 1)]
        add = Q.add
        for top in range(2, p + 1):
            for tail in product(range(top + 1), repeat=q - 1):
                m = top + sum(tail)
                if m > n // 2 + 2 * q:
                    continue
                w = (top,) + tail
                if any(w[i] == top and tuple(w[j] for j in add[i]) < w for i in range(1, q)):
                    continue
                total += 1
                b = [0] * q
                O = [0] * q
                for i, a in enumerate(w):
                    if not a:
                        continue
                    row = add[i]
                    k = row[i]
                    if 2 * a - 3 > b[k]:
                        b[k] = 2 * a - 3
                    if 2 * a - 1 > O[k]:
                        O[k] = 2 * a - 1
                    for j in range(i):
                        if w[j]:
                            v = a + w[j] - 1
                            k = row[j]
                            if v > b[k]:
                                b[k] = v
                            if v > O[k]:
                                O[k] = v
                B = sum(p if v >= p else v for v in b)
                U = sum(p if v >= p else v for v in O)
                assert U >= prices[m] and B >= prices[m] - 2, (p, mods, w)
                if U - B >= 3:
                    danger += 1
                    tied += B == prices[m] - 2
    return dict(
        domains=len(tests), profiles=total, loss_at_least_three=danger, tight_with_loss=tied
    )


def scan_differences():
    # Incrementally form restricted sums and diagonal values for anchored subsets.
    groups = [(n,) for n in range(3, 24)] + [
        (2, 3, 3),
        (2, 2, 5),
        (2, 10),
        (2, 2, 4),
        (2, 8),
        (4, 4),
        (2, 2, 2, 2),
        (2, 9),
        (2, 2, 2, 3),
    ]
    total = 0
    for mods in groups:
        G = Group(mods)
        n = G.n
        cyclic_group = len(mods) == 1
        hi = n // 2 + (3 if cyclic_group else min(4, pow(2, sum(i % 2 == 0 for i in mods)) // 2))
        targets = [None] + [mu(n, m) - 2 for m in range(1, n + 1)]
        row = [[1 << i for i in a] for a in G.add]
        A = [0]

        def add_next(start, S, diag):
            nonlocal total
            total += 1
            m = len(A)
            count = bin(S).count("1")
            assert count >= targets[m]
            missing = diag & ~S
            if count < 2 * m - 3 and missing:
                assert bin(missing).count("1") <= 2
                if cyclic_group:
                    assert n % 2 == 0
            if cyclic_group and count <= 2 * m - 3 and bin(missing).count("1") >= 3:
                marked = [a for a in A if row[a][a] & missing]
                ds = {(i - j) % n for i, j in combinations(A, 2)}
                assert any(
                    len({2 * i % n for i in marked if (i + d) % n in A or (i - d) % n in A}) <= 2
                    for d in ds
                )
            if m >= hi:
                return
            for i in range(start, n):
                sr = S
                ri = row[i]
                for j in A:
                    sr |= ri[j]
                A.append(i)
                add_next(i + 1, sr, diag | ri[i])
                A.pop()

        add_next(1, 0, 1)
    return total


def scan_hall():
    """Test expansion by directions in X whose negatives are outside X."""
    total = 0
    for n in range(3, 20):
        for A in subsets(n - 1):
            X = {i + 1 for i in A}
            Y = [i for i in X if n - i not in X]
            if len(Y) < 2:
                continue
            R = [{(i + j) % n for i in X if i != j} - X for j in Y]
            total += 1

            def visit(start, reached, count):
                assert len(reached) >= count - 1
                if count + len(R) - start <= len(reached) + 1:
                    return
                for j in range(start, len(R)):
                    visit(j + 1, reached | R[j], count + 1)

            visit(0, set(), 0)
    return total


def scan_unique():
    """Search for oversized matchings of sums with unique representations."""
    total = 0
    # Normalization by independent translations of X and Y.
    for n in range(4, 13):
        sets = [(0,) + tuple(i + 1 for i in A) for A in subsets(n - 1)]
        for i, X in enumerate(sets):
            for j in range(i + 1):
                Y = sets[j]
                if len(Y) < 3 or len(X) < 3 or len(X) + len(Y) > n + 1:
                    continue
                total += 1
                freq = [0] * n
                edges = [None] * n
                for a in X:
                    for b in Y:
                        k = (a + b) % n
                        freq[k] += 1
                        edges[k] = (a, b)
                if 1 not in freq:
                    continue
                limit = n - freq.count(0) - len(X) - len(Y) + 3
                E = [edges[k] for k in range(n) if freq[k] == 1]

                def search(available, left):
                    assert left >= 0
                    if left >= len(available):
                        return
                    for j, (x, y) in enumerate(available):
                        search(
                            [(a, b) for a, b in available[j + 1 :] if a != x and b != y], left - 1
                        )

                search(E, limit)
    return total


def scan_nested():
    """Test ordinary and restricted mixed sums of nested cyclic sets."""
    total = 0
    for n in range(3, 17):
        for x in range(2, n):
            for tail in combinations(range(1, n), x - 1):
                X = (0,) + tail
                rows = [sum(1 << ((i + j) % n) for j in X) for i in X]
                cross = [a ^ (1 << (2 * i % n)) for i, a in zip(X, rows)]
                cutoff = min(n + 1 - x, x)

                def walk(start, y, U, V):
                    nonlocal total
                    if y >= 2:
                        total += 1
                        u = bin(U).count("1")
                        if u >= x + y - 1:
                            assert u + bin(V).count("1") >= 2 * (x + y - 2)
                    if y < cutoff:
                        for j in range(start, x):
                            walk(j + 1, y + 1, U | rows[j], V | cross[j])

                walk(0, 0, 0, 0)
    return total


def extended():
    return {
        "profiles": scan_profiles(),
        "differences": scan_differences(),
        "hall": scan_hall(),
        "unique": scan_unique(),
        "nested": scan_nested(),
    }


def representation_checks():
    """Test Kneser and the multiplicity estimate on small ordered pairs."""
    count = 0
    for mods in [()] + all_groups(8):
        G = Group(mods)
        sets = list(subsets(G.n))
        for B in sets:
            for C in sets:
                reps = Counter(G.add[b][c] for b in B for c in C)
                H = G.period(reps)
                h = len(H)
                sat = len(G.sums(B, H)) + len(G.sums(C, H))
                assert len(reps) >= sat - h
                assert min(reps.values()) >= h - (sat - len(B) - len(C))
                assert min(reps.values()) >= len(B) + len(C) - len(reps)
                count += 1
    return count


@lru_cache(None)
def column_minimum(q, p, m):
    """Allowed orders of horizontal periods and periods containing a column."""
    assert 1 <= m <= p * q
    return min(
        d * (2 * ((m - 1) // d) + 1)
        for e in divisors(q)
        for d in (e, p * e)
    )


def column_checks():
    """Enumerate the refined minima without fixing where a maximum occurs."""
    totals = Counter()
    families = [(mods, p) for mods in [()] + all_groups(6) for p in range(1, 7)]
    families += [(mods, p) for mods in [(8,), (2, 4), (2, 2, 2)] for p in (1, 2, 3)]
    families += [((3,), p) for p in (8, 9, 10, 12)]
    for mods, p in families:
        G = Group(mods)
        q, n = G.n, G.n * p
        price = [0] + [column_minimum(q, p, i) for i in range(1, n + 1)]
        ordinary_best, restricted_best = [n + 1] * (n + 1), [n + 1] * (n + 1)
        for w in product(range(p + 1), repeat=q):
            m = sum(w)
            if m == 0:
                continue
            b, o = profile(G.add, w, p)
            cost = sum(b)
            ordinary_best[m] = min(ordinary_best[m], sum(o))
            restricted_best[m] = min(restricted_best[m], cost)
            assert cost >= price[m] - 2, (mods, p, w, b)
            if p % 2 == 0 and q % 2 and 2 * m == n + 2 and min(b) == p - 1:
                assert b.count(p - 1) <= 2
                totals["reflection"] += 1
            totals["profiles"] += 1
        assert ordinary_best[1:] == price[1:]
        for i in range(1, n + 1):
            totals["stronger"] += price[i] > mu(n, i)
            for j in range(n + 1 - i, n + 1):
                assert restricted_best[i] + restricted_best[j] >= n + price[i + j - n] - 2
                totals["dense_pairs"] += 1
        totals["families"] += 1

    # Nested sets are exactly the two highest layers of a single column class.
    for mods in [()] + all_groups(9):
        G = Group(mods)
        for w in product(range(3), repeat=G.n):
            c = sum(w) - G.n
            if c <= 0:
                continue
            X = {i for i in G.all if w[i] == 2}
            Y = {i for i in G.all if w[i]}
            V = summation(X, Y, G.add, True)
            assert len(G.S(X)) + len(V) >= G.n + mu(G.n, c) - 2
            totals["nested"] += 1

    # Independently form mixed columns by addition of points in the product.
    for mods, p in [((3,), 4), ((4,), 3), ((2, 2), 3), ((2,), 6), ((3,), 2)]:
        G, base = Group(mods + (p,)), Group(mods)
        h = G.n // p
        vectors = []
        for w in product(range(p + 1), repeat=h):
            if not sum(w):
                continue
            X = {p * i + t for i, a in enumerate(w) for t in range(a)}
            restricted = sum(buckets(base, p, w)[0])
            vectors.append((X, restricted))
        for X, value in vectors:
            for Y, _ in vectors:
                if len(X) < len(Y):
                    continue
                V = G.sums(X, Y)
                D = G.period(V)
                vertical = all(t in D for t in range(p))
                assert vertical or all(t % p == 0 for t in D)
                assert len(V) + value >= column_minimum(2 * h, p, len(X) + len(Y)) - 2
                if len(V) < min(column_minimum(h, p, len(X)), len(X) + len(Y) - 1):
                    totals["whole" if vertical else "horizontal"] += 1
                totals["mixed_pairs"] += 1
    assert min(totals[k] for k in ("stronger", "reflection", "horizontal", "whole")) > 0
    return dict(totals)


def dense_minimum(n, t, r, s):
    """Minimum for two sets with sizes r+s>n, t the number killed by two."""
    c = r + s - n
    assert 0 < c <= min(r, s)
    if c > t:
        return n
    for d in divisors(n):
        if d == 1 or d % 2 == 0:
            continue
        width = c * ((d + 1) // 2)
        if min(r, s) >= width and (c < t or (r - width) % d == 0):
            return n - 2
    return n - 1


def boundary_minimum(n, t, r):
    D = gcd(n, r)
    if t % D:
        return n - D
    extra = t >= 4 * D and any(
        d > 1 and d % 2 and min(r, n-r) >= D * (d+2) for d in divisors(n))
    return n - D - 1 - int(extra)


def boundary_witnesses():
    """Construct the three kinds of extremizers directly in the original group."""
    counts = Counter()
    for mods in all_groups(64):
        G = Group(mods)
        n = G.n
        T = {i for i in G.all if G.add[i][i] == 0}
        def cycle(x):
            result = [0]
            while G.add[result[-1]][x]:
                result.append(G.add[result[-1]][x])
            return result
        def blocks(H):
            unused = G.all - H
            while unused:
                I = G.sums({min(unused)}, H)
                unused -= I
                yield I
        for r in range(1, n):
            D = gcd(n, r)
            goal = boundary_minimum(n, len(T), r)
            a = r // D
            if len(T) % D:
                rem = D
                factors = []
                for e in mods:
                    h = gcd(rem, e)
                    factors.append(range(0, e, e // h))
                    rem //= h
                P = {G.index[v] for v in product(*factors)}
                X, w = set(), 0
                for I in blocks(P):
                    X |= I
                    if len(X) == r:
                        break
            else:
                P = {0}
                while len(P) < D:
                    P |= G.sums(P, {min(T-P)})
                if n-goal == D+1:
                    w = min(G.all-P)
                    sequence = cycle(G.sub[w][0])
                    d = next((i for i, k in enumerate(sequence[1:], 1) if k in P),
                             len(sequence))
                    X = G.sums(P, set(sequence[:a % d]))
                    H = G.sums(P, set(sequence))
                    for I in blocks(H):
                        if len(X) == r:
                            break
                        X |= I
                else:
                    d = min(k for k in divisors(n) if k > 1 and k % 2)
                    L = next(cycle(i) for i in range(1, n) if len(cycle(i)) == d)
                    w = min(T-P)
                    H = G.sums(P, set(L))
                    W = H | G.sums(H, {w})
                    v = min(T-W)
                    J = {L[-j] for j in range((d+1)//2)}
                    X = G.sums(P, J | G.sums({w}, J-{0}))
                    b = ((a-d)//2) % d
                    assert 1 <= b < d
                    Z = {L[((d+1)//2+j) % d] for j in range(b)}
                    X |= G.sums(G.sums(P, {v, G.add[v][w]}), Z)
                    for I in blocks(W):
                        if len(X) == r:
                            break
                        if v not in I:
                            X |= I
                    counts["nontrivial_lifts"] += D > 1
            Y = G.all - {G.sub[i][w] for i in X}
            assert (len(P), len(X), len(Y)) == (D, r, n-r)
            R = summation(X, Y, G.add, True)
            assert len(R) == goal, (mods, r, goal, X, Y, R)
            kind = n-D-goal
            counts[("ordinary", "one_extra", "two_extra")[kind]] += 1
            if kind == 2:
                assert G.all - G.sums(X, Y) == G.sums(P, {w})
                assert G.all - R == G.sums(P, {w}) | {0, L[1]}
    assert counts["nontrivial_lifts"] > 0
    return dict(counts)


def dense_checks():
    """Direct bit-set enumeration. Test the positions of the root cosets as well."""
    counts = Counter()
    for mods in [()] + all_groups(10):
        G = Group(mods)
        n = G.n
        doubles = [G.add[i][i] for i in range(n)]
        T = {i for i in G.all if doubles[i] == 0}
        t = len(T)
        masks = range(1 << n)
        size = list(map(bitcount, masks))
        best = [[n] * (n + 1) for _ in range(n + 1)]
        single = [n] * (n + 1)
        common = {}
        rs = [0] * len(masks)
        for X in masks:
            rs[X] = sum(1 << k for k in G.S(list(members(X))))
            single[size[X]] = min(single[size[X]], size[rs[X]])
        for X in range(1, 1 << n):
            r = size[X]
            rows = [sum(1 << G.add[i][j] for i in members(X) if i != j) for j in range(n)]
            sums_xy = [0] * len(masks)
            for Y in range(1, X + 1):
                sums_xy[Y] = sums_xy[Y & (Y - 1)] | rows[(Y & -Y).bit_length() - 1]
                s = size[Y]
                c = r + s - n
                if c < 0:
                    continue
                z = size[sums_xy[Y]]
                best[r][s] = best[s][r] = min(best[r][s], z)
                if c == 0:
                    D = gcd(n, r)
                    assert ordinary(n, r, s) == n - D
                    assert n - z <= (max(D, 2) if n % 2 else D + 2)
                    counts["boundary"] += 1
                    if n - z >= 3:
                        M = ((1 << n) - 1) ^ sums_xy[Y]
                        common[M] = gcd(common.get(M, n), D)
                    continue
                counts["pairs"] += 1
                assert size[rs[X & Y]] + z >= n + mu(n, c) - 2
                if z == n:
                    continue
                lost = list(members(((1 << n) - 1) ^ sums_xy[Y]))
                roots = [{i for i in members(X & Y) if doubles[i] == k} for k in lost]
                assert all(len(U) >= c for U in roots)
                k = lost[0]
                coset = {G.add[k][i] for i in T}
                assert G.S(roots[0]) <= coset
                assert len(G.S(roots[0])) >= mu(n, c) - 1
                if len(roots) == 2:
                    counts["two_missing"] += 1
                    assert G.sums(roots[0], roots[1]).isdisjoint(coset)
        # Translating the second input allows every forbidden difference.
        # For a prescribed M take the gcd across every pair missing at least M.
        # This gcd divides the one for any subfamily of such pairs.
        families = {}
        for lost, D in common.items():
            for k in range(n):
                translated = sum(1 << G.add[k][i] for i in members(lost))
                M = translated
                while M:
                    if size[M] >= 3:
                        families[M] = gcd(families.get(M, n), D)
                    M = (M - 1) & translated
        for M, D in families.items():
            assert size[M] <= (max(D, 2) if n % 2 else D + 2)
            counts["common_sets"] += 1
        for r in range(1, n + 1):
            if r < n:
                assert best[r][n-r] == boundary_minimum(n, t, r)
                counts["boundary_sizes"] += 1
                if n % 2:
                    assert best[r][n-r] == n - max(gcd(n, r), 2)
                    counts["odd_boundary_sizes"] += 1
            if 2 * r == n:
                assert single[r] == r - int(t % r == 0)
            if 2 * r > n:
                drop = 0 if 2 * r > n + t else (1 if n & (n - 1) == 0 else 2)
                assert single[r] == n - drop
            for s in range(n + 1 - r, n + 1):
                assert best[r][s] == dense_minimum(n, t, r, s), (mods, r, s)
                counts["sizes"] += 1
    G = Group((8,))
    assert G.S({0, 2, 4, 6}) == {0, 2, 4, 6}
    G = Group((2, 6))
    T = {i for i in G.all if G.add[i][i] == 0}
    X = T | {G.index[(0, 1)]}
    Y = X | {G.index[(0, 4)], G.index[(1, 1)]}
    assert (len(X), len(Y)) == (5, 7)
    lost = G.all - summation(X, Y, G.add, True)
    assert {G.elements[i] for i in lost} == {(0, 0), (0, 2), (1, 5)}
    assert len(lost) == gcd(G.n, len(X)) + 2

    # With 0 and z forbidden, the largest permitted second set is obtained
    # by removing every unequal partner of the first set. Compare each size
    # with the coset criterion, including groups having several involutions.
    for mods in [(12,), (2, 6), (3, 3), (15,), (2, 2, 3), (4, 4)]:
        G = Group(mods)
        n = G.n
        t = sum(G.add[i][i] == 0 for i in G.all)
        for z in range(1, n):
            d, k = 1, z
            while k:
                d += 1
                k = G.add[k][z]
            bad = [sum(1 << j for j in (G.sub[i][0], G.sub[i][z]) if i != j)
                   for i in range(n)]
            blocked = [0] * (1 << n)
            best = [0] * (n + 1)
            for X in range(1, 1 << n):
                blocked[X] = blocked[X & (X - 1)] | bad[(X & -X).bit_length() - 1]
                r = bitcount(X)
                best[r] = max(best[r], n - bitcount(blocked[X]))
            for r in range(1, n + 1):
                for s in range(n + 1 - r, n + 1):
                    c = r + s - n
                    low = c * ((d + 1) // 2)
                    allowed = d % 2 and c <= t and min(r, s) >= low and (
                        c < t or (r - low) % d == 0)
                    assert (s <= best[r]) == bool(allowed), (mods, z, r, s)
                    counts["specified"] += 1
    for j in range(1, 33):
        n, r, s = 6*j+3, 3*j-1, 3*j+5
        assert r != s and r+s == n+1 and ordinary(n, r, s) == n
        assert dense_minimum(n, 1, r, s) == n-2
        # A common two-element part on the subgroup of order three.
        # Divide the remaining cosets, paired by negation, between the sets.
        h = n // 3
        X, Y = {0, 2*h}, {0, 2*h}
        for i in range(1, h):
            if i < j:
                X.update((i, i+h, i+2*h))
            else:
                Y.update((-i + q*h) % n for q in range(3))
        assert (len(X), len(Y)) == (r, s)
        assert set(range(n)) - {(x+y) % n for x in X for y in Y if x != y} == {0, h}
        counts["unequal_examples"] += 1
    return dict(counts)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O or -OO. The checks require assertions.")
    if sys.argv[1:] not in ([], ["--extended"]):
        raise SystemExit("usage: python3 -IB -W error verify.py [--extended]")
    check_arithmetic()
    result = {"small_groups": small_groups(), "examples": example_checks()}
    assert falsifiers() == result["examples"]["lifts"]
    result["representation_pairs"] = representation_checks()
    result["columns"] = column_checks()
    result["dense"] = dense_checks()
    result["boundary_examples"] = boundary_witnesses()
    result["odd_levels"] = odd_checks()
    result["index_two"] = even_checks()
    result["bitmask_pairs"] = mask_checks()
    normalized, mixed = normalized_checks()
    result["supplementary"] = dict(
        normalized=normalized,
        mixed=mixed,
        visible_losses=weight_checks(),
        periodic=periodic_checks(),
        exceptional=exceptional_checks(),
        progressions=progression_checks(),
        intervals=sharp_and_symbolic(),
    )
    # Fix the enumeration ranges as well as checking the inequalities.
    assert result["columns"]["profiles"] == 446386
    assert result["columns"]["mixed_pairs"] == 83354
    assert result["dense"]["pairs"] == 367195
    assert result["dense"]["sizes"] == 347
    assert result["dense"]["boundary"] == 162925
    assert result["dense"]["boundary_sizes"] == 70
    assert result["dense"]["unequal_examples"] == 32
    assert result["boundary_examples"] == dict(
        one_extra=3031, ordinary=803, two_extra=222, nontrivial_lifts=26)
    assert result["dense"]["common_sets"] == 573
    assert result["dense"]["odd_boundary_sizes"] == 28
    assert result["dense"]["specified"] == 6654
    assert result["odd_levels"]["profiles"] == 167347
    assert result["odd_levels"]["descent"] == 28
    assert result["index_two"]["dense_size_pairs"] == 765
    assert result["index_two"]["subsets_through_14"] == 37883
    assert result["representation_pairs"] == 216643
    assert result["bitmask_pairs"]["cross_pairs"] == 1055391
    assert (normalized, mixed) == (88654, 104976)
    assert sum(result["supplementary"]["visible_losses"].values()) == 42969
    assert result["supplementary"]["exceptional"]["patterns"] == 29810
    if sys.argv[1:]:
        result["extended"] = extended()
        assert result["extended"]["profiles"]["profiles"] == 5725849
        assert result["extended"]["differences"] == 16514202
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
