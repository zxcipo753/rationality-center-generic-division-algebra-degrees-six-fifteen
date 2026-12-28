#!/usr/bin/env python3
"""Finite checks for Rationality of the center of the generic division
algebra in degrees six and fifteen. Requires Python 3.8+ with assertions.

Run with --classes for generators, class sizes and cohomology data.
Completeness of the subgroup list is checked against published totals.
The integer calculations and chart tests do not prove the geometric
descent assertions, the general prime bound or the rationality theorems.
"""

import sys
from fractions import Fraction as Q
from collections import Counter, defaultdict
from itertools import permutations, product, combinations
from math import gcd, factorial


def ident(n):
    return bytes(range(n))


def table(g):
    return g.ljust(256, b"\0")


def inverse(g):
    ans = bytearray(len(g))
    for i, x in enumerate(g):
        ans[x] = i
    return bytes(ans)


def generate(n, gens):
    e = ident(n)
    seen = {e}
    frontier = [e]
    tabs = [table(x) for x in gens]
    for y in frontier:
        for t in tabs:
            z = y.translate(t)
            if z not in seen:
                seen.add(z)
                frontier.append(z)
    return seen


def cycle_type(g):
    left = (1 << len(g)) - 1
    sizes = []
    while left:
        i = left.bit_length() - 1
        j, m = i, 0
        while True:
            left ^= 1 << j
            m += 1
            j = g[j]
            if i == j:
                break
        sizes.append(m)
    return tuple(sorted(sizes))


def parts(n, elements):
    rem = set(range(n))
    answer = []
    while rem:
        i = min(rem)
        orbit = sorted({g[i] for g in elements})
        rem.difference_update(orbit)
        answer.append(tuple(orbit))
    return tuple(sorted(answer, key=lambda b: (len(b), b)))


class Group:
    def __init__(self, n, gens, elements=None):
        self.n, self.gens = n, tuple(gens)
        self.h = generate(n, gens) if elements is None else elements
        self.blocks = parts(n, self.h)
        self.sizes = tuple(map(len, self.blocks))
        self.sig = (
            len(self.h),
            self.sizes,
            tuple(sorted(Counter(map(cycle_type, self.h)).items())),
        )
        self.constraints = []
        chain = self.h
        for i in range(n):
            orbit = sorted({x[i] for x in chain})
            if len(orbit) > 1:
                self.constraints.append((i, orbit[1:]))
                chain = [x for x in chain if x[i] == i]
            if len(chain) == 1:
                break


def transporters(src, dst):
    """One representative per coset gH with g H g^{-1} = dst."""
    if src.sizes != dst.sizes:
        return
    if len(src.h) == factorial(src.n):
        yield ident(src.n)
        return
    if len(src.h) * 2 == factorial(src.n) and src.n >= 3:
        yield ident(src.n)
        yield bytes([1, 0]) + ident(src.n)[2:]
        return
    a = bytearray(src.n)
    back = bytearray(src.n)
    groups = [[z for z in dst.blocks if len(z) == size] for size in sorted(set(src.sizes))]
    checks = [[] for _ in range(src.n)]
    for i, js in src.constraints:
        for j in js:
            checks[j].append(i)

    def visit(idx):
        if idx == src.n:
            t, u = table(bytes(a)), bytes(back)
            if all(u.translate(table(g)).translate(t) in dst.h for g in src.gens):
                yield bytes(a)
            return
        for j in targets[idx]:
            if used[j] or any(a[i] > j for i in checks[idx]):
                continue
            a[idx], back[j], used[j] = j, idx, True
            yield from visit(idx + 1)
            used[j] = False

    targets = [None] * src.n
    used = [False] * src.n
    for choice in product(*(permutations(b) for b in groups)):
        for b, c in zip(src.blocks, [x for y in choice for x in y]):
            for i in b:
                targets[i] = c
        yield from visit(0)


def perfect_seeds(n):
    e = ident(n)

    def cyc(*args):
        a = bytearray(e)
        for i, j in zip(args, args[1:] + args[:1]):
            a[i] = j
        return bytes(a)

    if n >= 5:
        yield [cyc(0, 1, i) for i in range(2, n)]
    if n in (6, 8):
        p = n - 1
        yield [
            cyc(*range(p)),
            bytes([p] + [(-pow(i, p - 2, p)) % p for i in range(1, p)] + [0]),
        ]
    if n in (7, 8):
        s = 8 - n
        gens = [
            bytes(f(i + s) - s for i in e)
            for f in (lambda i: (i * 2) % 8 + i // 4, lambda i: i ^ ((i & 1) << 1))
        ]
        if n == 8:
            gens.append(bytes(i ^ 1 for i in e))
        yield gens
    if n == 9:
        powers = [1]
        for _ in range(6):
            y = powers[-1] << 1
            powers.append(y ^ (11 if y & 8 else 0))
        inv = {v: powers[-i] for i, v in enumerate(powers)}
        inv.update({0: 8, 8: 0})
        yield [cyc(*powers), bytes(inv[i] for i in e), bytes(i ^ 1 for i in range(8)) + b"\x08"]


def subgroups(bound):
    """Classes without fixed points, extended to any degree by restoring the fixed points."""
    primes = (2, 3, 5, 7)
    groups = []
    for n in range(bound + 1):
        current = []
        buckets = defaultdict(list)

        def put(a):
            assert all(t > 1 for t in a.sizes)
            for b in buckets[a.sig]:
                if next(transporters(a, b), None) is not None:
                    return
            buckets[a.sig].append(a)
            current.append(a)

        if n == 0:
            put(Group(0, []))
        for gens in perfect_seeds(n):
            put(Group(n, gens))
        for m in range(n + 1):
            for a in groups[m] if m < n else current:
                if m == n == 0:
                    a.norm = [b""]
                    continue
                if m == n:
                    a.norm = list(transporters(a, a))
                r = n - m
                if r == 1:
                    continue
                eligible = [p for p in primes if r % p == 0 and (r > 0 or len(a.norm) % p == 0)]
                if not eligible:
                    continue
                base = [h + ident(n)[m:] for h in a.gens]
                for t in a.norm:
                    power = ident(m)
                    for j in range(1, max(eligible) + 1):
                        power = power.translate(table(t))
                        if power in a.h:
                            break
                    if power not in a.h:
                        continue
                    for p in eligible:
                        if j != p and not (r and j == 1):
                            continue
                        x = t + bytes(
                            m + i + 1 - (p if (i + 1) % p == 0 else 0) for i in range(r)
                        )
                        new = Group(n, base + [x])
                        assert len(new.h) == p * len(a.h)
                        put(new)
        groups.append(current)
        total = sum(
            factorial(n) // (len(a.norm) * len(a.h) * factorial(n - a.n))
            for row in groups
            for a in row
        )
        assert sum(map(len, groups)) == CLASSES[n] and total == SUBGROUPS[n]
    return groups


# External totals from Naughton and Pfeiffer, Tables 1 and 15.
# Used only as checks on the classes constructed from generators.
CLASSES = [1, 1, 2, 4, 11, 19, 56, 96, 296, 554]
SUBGROUPS = [1, 1, 2, 6, 30, 156, 1455, 11300, 151221, 1694723]


def inc(v, k, z):
    if z:
        u = v.get(k, 0) + z
        if u:
            v[k] = u
        else:
            v.pop(k, None)


def addto(v, w, z=1):
    if z:
        for i, a in w.items():
            inc(v, i, a * z)
    return v


def sparse_smith(rows):
    """Rank and nonunit Smith factors of a sparse integer row presentation.
    Pivot by Euclidean row operations. If pivot divides its column and row,
    column clearing at that position is implicit. If a smaller non-divisible
    entry survives in the rectangle, add its row to the pivot and repeat.
    """
    rows = [dict(r) for r in rows if r]
    rank, factors = 0, []
    while rows:
        k = next(
            (i for i, row in enumerate(rows) if 1 in row.values() or -1 in row.values()), 0
        )
        pivot = rows.pop(k)
        while True:
            j = min(pivot, key=lambda a: abs(pivot[a]))
            d = pivot[j]
            swap = None
            for i, row in enumerate(rows):
                a = row.get(j, 0)
                if a:
                    addto(row, pivot, -(a // d))
                    if j in row:
                        swap = i
                        break
            if swap is not None:
                rows[swap], pivot = pivot, rows[swap]
                continue
            # Column j now vanishes off the pivot row.
            if abs(d) != 1:
                for l in list(pivot):
                    if l != j:
                        inc(pivot, l, -(pivot[l] // d) * d)
                if len(pivot) > 1:
                    continue
                bad = next((r for r in rows if any(v % d for v in r.values())), None)
                if bad:
                    addto(pivot, bad)
                    continue
                factors.append(abs(d))
            rank += 1
            rows = [r for r in rows if r]
            break
    assert all(v % u == 0 for u, v in zip(factors, factors[1:]))
    return rank, tuple(factors)


def tensor_action(g):
    """Columns on I tensor I, basis (e_i-e_b) tensor (e_j-e_b)."""
    b = len(g) - 1
    cols = []
    for i in range(b):
        for j in range(b):
            v = {}
            for a, s in ((g[i], 1), (g[b], -1)):
                for c, t in ((g[j], 1), (g[b], -1)):
                    if a != b and c != b:
                        inc(v, b * a + c, s * t)
            cols.append(v)
    return cols


def transpose(cols, d):
    out = [{} for _ in range(d)]
    for j, c in enumerate(cols):
        for i, a in c.items():
            out[i][j] = a
    return out


def diffrelations(gens, dual):
    for g in gens:
        cols = tensor_action(g)
        if dual:  # inverse generators generate the same group
            cols = transpose(cols, len(cols))
        for i, c in enumerate(cols):
            inc(c, i, -1)
            if c:
                yield c


def pair_formula(n, gens, blocks):
    """Orbit sums of the directed edges -> orbit sums of vertices."""
    loc = {i: j for j, b in enumerate(blocks) for i in b}
    seen = set()
    rows = []
    for i in range(n):
        for j in range(n):
            if (i, j) in seen:
                continue
            queue = [(i, j)]
            seen.add((i, j))
            for a, b in queue:
                for g in gens:
                    p = (g[a], g[b])
                    if p not in seen:
                        seen.add(p)
                        queue.append(p)
            u, v = loc[i], loc[j]
            if u != v:
                assert len(queue) % len(blocks[u]) == len(queue) % len(blocks[v]) == 0
                rows.append({u: len(queue) // len(blocks[u]), v: -len(queue) // len(blocks[v])})
    r, fac = sparse_smith(rows)
    assert r == len(blocks) - 1
    return len(seen), fac


def gcd_list(values):
    d = 0
    for i in values:
        d = gcd(d, i)
    return d


def sha_order(sig):
    d = gcd_list(sig[1])
    l = 1
    for typ, count in sig[2]:
        u = gcd_list(typ)
        l *= u // gcd(l, u)
    assert d % l == 0
    return d // l


def cohomology(n, gens, blocks, sig):
    r, t = sparse_smith(diffrelations(gens, False))
    s, u = sparse_smith(diffrelations(gens, True))
    fixed = sum(cnt * (typ.count(1) - 1) ** 2 for typ, cnt in sig[2])
    assert r == s and fixed == sig[0] * ((n - 1) ** 2 - r)
    seen, z = pair_formula(n, gens, blocks)
    assert seen == n * n and z == u
    assert all(sig[0] % d == 0 for d in t + u)
    return u, t, sha_order(sig)


def census():
    groups = subgroups(9)
    normalizer_test(groups)
    class_count = subgroup_count = 0
    for n in range(2, 10):
        hist = Counter()
        rows = []
        for m in range(n + 1):
            for a in groups[m]:
                gens = [g + ident(n)[m:] for g in a.gens]
                blocks = a.blocks + tuple((i,) for i in range(m, n))
                sig = (
                    len(a.h),
                    tuple(map(len, blocks)),
                    tuple(((1,) * (n - m) + typ, k) for typ, k in a.sig[2]),
                )
                z = cohomology(n, gens, blocks, sig)
                if m < n:
                    assert z == ((), (), 1)
                weight = factorial(n) // (len(a.norm) * len(a.h) * factorial(n - m))
                hist[z] += 1
                rows.append((weight, z))
                if "--classes" in sys.argv:
                    print(
                        n,
                        len(rows),
                        "generators",
                        ["".join(map(str, g)) for g in gens],
                        "order",
                        len(a.h),
                        "conjugates",
                        weight,
                        "H1,H1dual,|Sha2|",
                        z,
                    )
        assert sum(c for c, _ in rows) == SUBGROUPS[n] and len(rows) == CLASSES[n]
        print(
            "S%d: %d classes, %d subgroups" % (n, len(rows), SUBGROUPS[n]),
            sorted(hist.items()),
            flush=True,
        )
        counts = tuple(
            (sum(test(z) for _, z in rows), sum(w for w, z in rows if test(z)))
            for test in (lambda z: bool(z[0]), lambda z: bool(z[1]), lambda z: z[2] > 1)
        )
        assert (
            counts
            == {
                2: ((0, 0), (0, 0), (0, 0)),
                3: ((0, 0), (0, 0), (0, 0)),
                4: ((1, 3), (2, 2), (2, 2)),
                5: ((0, 0), (0, 0), (0, 0)),
                6: ((15, 365), (3, 36), (3, 36)),
                7: ((0, 0), (0, 0), (0, 0)),
                8: ((110, 54488), (26, 13695), (63, 23404)),
                9: ((70, 135380), (9, 21560), (16, 41720)),
            }[n]
        )
        class_count += len(rows)
        subgroup_count += sum(w for w, _ in rows)
        print(" nonzero (classes, subgroups)", counts, flush=True)
    assert (class_count, subgroup_count) == (1038, 1858893)
    print("Census totals:", class_count, "classes,", subgroup_count, "subgroups")


def controls():
    for p, n in [(2, 4), (2, 8), (3, 9)]:
        d = 2 if n in (4, 9) else 3
        gen = [
            bytes(
                i + p**j if (i // (p**j)) % p < p - 1 else i - (p - 1) * p**j for i in range(n)
            )
            for j in range(d)
        ]
        a = Group(n, gen)
        z = cohomology(n, gen, a.blocks, a.sig)
        assert z == ((), (p,) * (d * (d - 1) // 2), n // p)
        print("regular", p, d, z)
    for n in [8, 9]:
        p = 2 if n == 8 else 3
        gen = []
        step = 1
        while step < n:
            for i in range(0, n, p * step):
                g = bytearray(ident(n))
                g[i : i + p * step] = g[i + step : i + p * step] + g[i : i + step]
                gen.append(bytes(g))
            step *= p
        a = Group(n, gen)
        assert len(a.h) == (128 if n == 8 else 81)
        z = cohomology(n, gen, a.blocks, a.sig)
        print("Sylow", n, z)
        assert z == ((), (), 1)
    v = [bytes([1, 0, 3, 2, 4, 5]), bytes([0, 1, 3, 2, 5, 4])]
    a = Group(6, v)
    assert len(a.h) == 4 and sha_order(a.sig) == 2
    assert cohomology(6, v, a.blocks, a.sig) == ((2, 2), (2,), 2)


def bareiss(matrix):
    a = [list(r) for r in matrix]
    size = len(a)
    if not size:
        return 1
    sign = den = 1
    for j in range(size - 1):
        i = next((i for i in range(j, size) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        h = a[j][j]
        for i in range(j + 1, size):
            b = a[i][j]
            if not b and h == den:
                continue
            for l in range(j + 1, size):
                z = a[i][l] * h - b * a[j][l]
                assert z % den == 0
                a[i][l] = z // den
        den = h
    return sign * a[-1][-1]


def determinant(cols, keys):
    assert len(cols) == len(keys)
    return bareiss([[v.get(k, 0) for k in keys] for v in cols])


def adjacent(n):
    for i in range(n - 1):
        g = bytearray(ident(n))
        g[i], g[i + 1] = i + 1, i
        yield bytes(g)


def acted(g, v):
    return {(g[i], g[j]): a for (i, j), a in v.items()}


def bd(v):
    out = {}
    for (i, j), a in v.items():
        inc(out, i, a)
        inc(out, j, -a)
    return out


def sym(v):
    out = {}
    for (i, j), a in v.items():
        if i != j:
            inc(out, tuple(sorted((i, j))), a)
    return out


def edge_action(g, v):
    return {tuple(sorted((g[i], g[j]))): a for (i, j), a in v.items()}


def triangle(i, j, b):
    return {(i, j): 1, (j, b): 1, (b, i): 1}


def odd_split(n, edges):
    # Columns (image of the parity lattice, kernel line, section of U)
    b = n - 1
    kernel = []

    def incidence(w):
        return [sum(a for ij, a in w.items() if i in ij) for i in range(n)]

    for i, j in edges:
        w = {(i, j): 2} if j == b else {(i, j): 1, (i, b): 1, (j, b): 1}
        d = incidence(w)
        assert not any(x % 2 for x in d)
        kernel.append((w, [-x // 2 for x in d], 0))
    kernel.append(({}, [-1] * n, 2))

    def section(i):
        return (
            {ij: 1 for ij in edges if i in ij},
            [(3 - n) // 2 if i == j else 0 for j in range(n)],
            -1,
        )

    data = kernel + [section(i) for i in range(n)]
    for l, (w, u, z) in enumerate(data):
        assert [s + 2 * t + z for s, t in zip(incidence(w), u)] == [
            int(l == len(kernel) + i) for i in range(n)
        ]
    assert abs(bareiss([[w.get(ij, 0) for ij in edges] + u + [z] for w, u, z in data])) == 1
    for g in adjacent(n):
        for i in range(n):
            w, u, z = section(i)
            assert (edge_action(g, w), [u[j] for j in inverse(g)], z) == section(g[i])


def lattices(n):
    b = n - 1
    vertices = range(n)
    allkeys = list(product(vertices, repeat=2))
    edges = list(combinations(vertices, 2))
    off = [(i, j) for i, j in allkeys if i != j]
    tree = [{(i, b): 1} for i in range(b)]
    loops = [{(i, i): 1} for i in vertices]
    basis = []
    for i, j in product(range(b), repeat=2):
        v = {(i, j): 1, (i, b): -1, (b, j): -1, (b, b): 1}
        assert all(
            sum(v.get((r, s), 0) for r in vertices)
            == sum(v.get((s, r), 0) for r in vertices)
            == 0
            for s in vertices
        )
        basis.append({ij: a for ij, a in v.items() if ij[0] != ij[1]})
    assert len(basis) + 2 * n == n * n + 1
    assert abs(determinant(basis + loops + tree, allkeys)) == 1
    assert all(not bd(w) for w in basis + loops)
    assert [bd(t) for t in tree] == [{i: 1, b: -1} for i in range(b)]
    for g in adjacent(n):
        for ij in allkeys:
            v = {ij: 1}
            assert bd(acted(g, v)) == {g[i]: a for i, a in bd(v).items()}
        for w, expansion in zip(basis, tensor_action(g)):
            x = {}
            for j, a in expansion.items():
                addto(x, basis[j], a)
            assert acted(g, w) == x and sym(x) == edge_action(g, sym(w))
    pairs = list(combinations(range(b), 2))
    cycles, lifts = [], []
    for i, j in pairs:
        w = addto(triangle(i, j, b), triangle(j, i, b), -1)
        assert not sym(w) and not bd(w)
        cycles.append(w)
        lifts.append(triangle(i, j, b))
    lifts += [{(i, b): 1, (b, i): 1} for i in range(b)]
    assert abs(determinant(cycles + lifts + tree, off)) == 1
    assert abs(determinant([sym(v) for v in lifts], edges)) == 2**b
    for g in adjacent(n):
        for w in cycles:
            h = acted(g, w)
            z = {}
            for ij, c in zip(pairs, cycles):
                addto(z, c, h.get(ij, 0))
            assert h == z
    if n % 2:
        odd_split(n, edges)
    if n >= 3:
        # Normalize y_{i,b} and y_{0,1} using projective scale and torus.
        chart = [(i, b) for i in range(b)] + [(0, 1)]
        assert (
            abs(
                bareiss([[1] + [int(i == r) - int(j == r) for r in range(b)] for i, j in chart])
            )
            == 1
        )
    print(
        "lattices n=%d: flow %d, with loops %d, full %d, exterior %d"
        % (n, b * b, b * b + n, b * b + 2 * n, len(cycles))
    )


def normalizer_test(groups):
    cases = []
    for a in groups[7]:
        if a.sizes == (7,):
            k = sum(m for typ, m in a.sig[2] if typ == (7,)) // 6
            d = len(a.h) // (7 * k)
            cases.append((len(a.h), d, 5040 // len(a.h)))
    assert sorted(cases) == [
        (7, 1, 720),
        (14, 2, 360),
        (21, 3, 240),
        (42, 6, 120),
        (168, 3, 30),
        (2520, 3, 2),
        (5040, 6, 1),
    ]
    assert 6 + min(index for _, d, index in cases if d <= 2) == 366
    for p in (5, 7, 11, 13):
        # W^P has basis z_d (sum of consistently oriented edges of step d).
        # Project norms of all basis triangles onto that basis.
        mid = (p - 1) // 2

        def winding(v):
            return sum((j - i) * a for (i, j), a in v.items()) % p

        def norm(v):
            s = {}
            for i in range(p):
                addto(s, acted(bytes((i + j) % p for j in range(p)), v))
            return s

        def coords(s):
            return {j: s[0, j] for j in range(1, mid + 1) if (0, j) in s}

        def value(s):
            return sum(j * a for j, a in coords(s).items()) % p

        rows = []
        for i, j in combinations(range(p - 1), 2):
            t = triangle(i, j, p - 1)
            assert not winding(t)
            s = norm(addto(t, triangle(j, i, p - 1), -1))
            assert value(s) == 0
            rows.append(coords(s))
        assert sparse_smith(rows) == (mid, (p,))
        z1 = norm({(0, 1): 1, (1, 0): -1})
        for a in range(1, p):
            g = bytes(i * a % p for i in range(p))
            assert value(acted(g, z1)) == a
            assert inverse(g)[1] * a % p == 1
        if p > 7:
            units = [a for a in range(1, p) if gcd(a, p - 1) == 1]
            assert len(units) > 2
    print("S7: (subgroup order, normalizer quotient order, index)", sorted(cases))


# First-order exact arithmetic in Q or F_p. No numerical rank tolerances.
class Jet:
    p = 0

    def __init__(self, v, dx=()):
        self.v = v % self.p if self.p else Q(v)
        self.dx = tuple(a % self.p if self.p else Q(a) for a in dx)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Jet) else Jet(x)

    def pair(self, b):
        b = Jet.lift(b)
        return b, zip(self.dx or (0,) * len(b.dx), b.dx or (0,) * len(self.dx))

    def __add__(self, b):
        b, ps = self.pair(b)
        return Jet(self.v + b.v, [a + c for a, c in ps])

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, [-a for a in self.dx])

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        b, ps = self.pair(b)
        return Jet(self.v * b.v, [a * b.v + c * self.v for a, c in ps])

    __rmul__ = __mul__

    def inv(self):
        assert self.v
        v = pow(self.v, -1, self.p) if self.p else 1 / self.v
        return Jet(v, [-a * v * v for a in self.dx])

    def __truediv__(self, b):
        return self * Jet.lift(b).inv()

    def __rtruediv__(self, b):
        return self.inv() * b

    def __eq__(self, b):
        b, ps = self.pair(b)
        return self.v == b.v and all(a == c for a, c in ps)


def variables(values):
    n = len(values)
    return [Jet(a, [int(i == j) for j in range(n)]) for i, a in enumerate(values)]


def inverse_matrix(a):
    n = len(a)
    m = [
        [Jet.lift(x) for x in row] + [Jet(int(i == j)) for j in range(n)]
        for i, row in enumerate(a)
    ]
    assert all(len(r) == 2 * n for r in m)
    for j in range(n):
        i = next(i for i in range(j, n) if m[i][j].v)
        m[i], m[j] = m[j], m[i]
        q = m[j][j].inv()
        m[j] = [x * q for x in m[j]]
        for i in range(n):
            if i != j:
                m[i] = [x - m[i][j] * y for x, y in zip(m[i], m[j])]
    return [r[n:] for r in m]


def jacobian(y):
    assert all(len(z.dx) == len(y) for z in y)
    inverse_matrix([z.dx for z in y])


def matmul(m, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in m]


def on_vector(m, v):
    return [sum(a * b for a, b in zip(r, v)) for r in m]


def degree_two():
    a, b, z = variables([2, 3, 1] if Jet.p != 3 else [0, 2, 1])
    e, f, h = a * (1 - a), b * (1 - b) - z, a * b + (1 - a) * (1 - b)
    jacobian([e, f, h])
    assert (1 - a) * (1 - b) + a * b == h
    assert (h - 1 + a) / (2 * a - 1) == b
    assert e == a - a * a and b * (1 - b) - f == z


def degree_three():
    # Select points of the open chart if they exist in the prime field.
    # p=2,3 are covered separately by polynomial and Laurent identities.
    if Jet.p in (2, 3):
        return
    u, v = next(
        (a, b)
        for a, b in product(range(1, 8), repeat=2)
        if len({0, a % (Jet.p or 100), b % (Jet.p or 100), (1 - a - b) % (Jet.p or 100)}) == 4
    )
    p, q, w, l = variables([u, v, 2, 3])
    r = 1 - p - q
    s = l * l * w * (1 - w) / (p * q * r)
    a, b, c, x, y = s * p, s * q, s * r, l * s * w, l * s * (1 - w)
    assert a * b * c == x * y and (x + y) / (a + b + c) == l and x / (x + y) == w
    assert [a / s, b / s, c / s] == [p, q, r]
    jacobian([a, b, c, x])

    def descent(i, j, k, t):
        even = i * i * j + j * j * k + k * k * i
        odd = j * j * i + k * k * j + i * i * k
        return [i * j + i * k + j * k, i * j * k, even * t + odd * (1 - t), l]

    f = descent(p, q, r, w)
    jacobian(f)
    assert f == descent(q, r, p, w) == descent(q, p, r, 1 - w)
    even = p * p * q + q * q * r + r * r * p
    odd = q * q * p + r * r * q + p * p * r
    assert (f[2] - odd) / (even - odd) == w
    assert (f[0] * p - f[1]) == p * p * (1 - p)


def symbolic_three():
    # Laurent monomials in p,q,r,l,w,(1-w), with independent formal labels.
    # Equality here proves identities before imposing the additive relations.
    def mul(*e):
        return tuple(map(sum, zip(*e)))

    def div(a, b):
        return tuple(i - j for i, j in zip(a, b))

    p, q, r, l, w, v = [tuple(int(i == j) for i in range(6)) for j in range(6)]
    s = div(mul(l, l, w, v), mul(p, q, r))
    a, b, c, x, y = [mul(s, t) for t in (p, q, r, mul(l, w), mul(l, v))]
    assert mul(a, b, c) == mul(x, y)
    assert [div(t, s) for t in (a, b, c)] == [p, q, r]
    assert div(x, mul(s, l)) == w and div(y, mul(s, l)) == v
    # Test Vandermonde identity and the affine descent under both generators.
    # All polynomials tested have degree at most 3 in each indeterminate.
    for p, q, r, w in product(range(4), repeat=4):

        def d(a, b, c):
            return a * a * b + b * b * c + c * c * a

        u, v = d(p, q, r), d(q, p, r)
        assert u - v == (p - q) * (p - r) * (q - r)
        assert u == d(q, r, p) and v == d(r, q, p)
        y = v + (u - v) * w
        assert y == u + (v - u) * (1 - w) and y - v == (u - v) * w
    # Kernel of directed-edge boundary in degree 3 has the indicated basis.
    off = [(i, j) for i in range(3) for j in range(3) if i != j]
    pair = [{(i, j): 1, (j, i): 1} for i, j in combinations(range(3), 2)]
    x, y = triangle(0, 1, 2), triangle(1, 0, 2)
    assert addto(dict(x), y) == {e: 1 for e in off}
    assert abs(determinant(pair + [x, {(0, 2): 1}, {(1, 2): 1}], off)) == 1


def segre():
    # Split slice over the geometric point. u=(u0,u1), v=(v0,v1,v2).
    # The two triples of u sum to zero. The first two u and first three v
    # form identity matrices. All entries below lift to integers.
    z = variables([1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0])

    def unpack(w):
        a, b, c, d = w[:4]
        u = [[1, 0], [0, 1], [-1, -1], [a, b], [c, d], [-a - c, -b - d]]
        v = [[1, 0, 0], [0, 1, 0], [0, 0, 1]] + [w[j : j + 3] for j in (4, 7, 10)]
        return u, v

    u, v = unpack(z)

    def tensor(x, y):
        return [a * b for a in x for b in y]

    raw = [tensor(x, y) for x, y in zip(u, v)]
    inverse_matrix(raw)
    for col in raw:
        for i, j in combinations(range(3), 2):
            assert col[i] * col[3 + j] == col[j] * col[3 + i]
    # x_i r_i^t summed, r_i first or second standard vector.
    eq = [
        [Jet.lift(x[k]) if i // 3 == j else Jet(0) for i, x in enumerate(u)]
        for j in range(2)
        for k in range(2)
    ]
    assert all(sum(row) == 0 for row in eq)
    inverse_matrix([[r[i] for i in (0, 1, 3, 4)] for r in eq])
    for j in range(2):
        assert all(sum(row[j * 3 : j * 3 + 3]) == 0 for row in eq)

    # Recovery of the 12 quotient parameters from columns alone, then
    # recovery of the slice with its one additional scale.
    def recover(cols):
        uv = []
        for col in cols:
            i, k = next(
                (i, k) for i in range(2) for k in range(3) if Jet.lift(col[3 * i + k]).v
            )
            uv.append(
                (
                    [Jet.lift(col[k]), Jet.lift(col[3 + k])],
                    [Jet.lift(col[3 * i + l]) / col[3 * i + k] for l in range(3)],
                )
            )

        def wedge(a, b):
            return a[0] * b[1] - a[1] * b[0]

        xx, yy = [], []
        for j in (0, 3):
            for i in range(3):
                f = wedge(uv[j + (i + 1) % 3][0], uv[j + (i + 2) % 3][0])
                xx.append([f * b for b in uv[j + i][0]])
                yy.append([b / f for b in uv[j + i][1]])
        a = inverse_matrix(list(zip(*xx[:2])))
        b = inverse_matrix(list(zip(*yy[:3])))
        xx = [on_vector(a, x) for x in xx]
        yy = [on_vector(b, y) for y in yy]
        f = xx[3][0]
        return [xx[3][1] / f, xx[4][0] / f, xx[4][1] / f] + [f * h for y in yy[3:] for h in y]

    coords = recover(raw)
    a = [[1, 1], [0, 1]]
    b = [[1, 0, 0], [2, 1, 0], [1, 1, 1]]
    assert recover([tensor(on_vector(a, x), on_vector(b, y)) for x, y in zip(u, v)]) == coords
    t = z[0]
    jacobian([t] + coords)
    assert [t] + [t * c for c in coords[:3]] + [c / t for c in coords[3:]] == z
    # Differential of x tensor y on the affine chart x_0=1.
    a, b, c, d = variables([2, 1, 3, 4])
    h = tensor([1, a], [b, c, d])
    jacobian(h[:4])
    assert h[3] / h[0] == a


def projection():
    # P(Hom(k^3,k^2)): (column 0 normalised, column 1, kernel)
    a, b, c, x, y = variables([2, 3, 7, 1, 3])
    h, k = -x - b * y, -a * x - c * y
    jacobian([a, b, c, h, k])
    assert h + x + b * y == 0 and k + a * x + c * y == 0
    assert (a * h - k) / (c - a * b) == y and (b * k - c * h) / (c - a * b) == x


def frames(n):
    # Dense chart over a split algebra: ordered columns g_i and the
    # operator D taking w to w'. The unordered inverse is by eigenlines.
    if Jet.p and Jet.p < n:
        return
    choices = [
        int(i == j) + int(i == 0 and j == 1) for i in range(n) for j in range(n) if i != j
    ]
    t = iter(variables(choices))
    g = [[Jet(1) if i == j else next(t) for j in range(n)] for i in range(n)]
    h = inverse_matrix(g)
    w = [Jet(1 + (i == 0)) for i in range(n)]
    wp = [Jet(i + (i == 0)) for i in range(n)]
    d = [b / a for a, b in zip(on_vector(h, w), on_vector(h, wp))]
    assert len(set(z.v for z in d)) == n
    m = matmul([[x * y for x, y in zip(row, d)] for row in g], h)
    assert on_vector(m, w) == wp
    assert matmul(m, g) == [[x * y for x, y in zip(row, d)] for row in g]
    jacobian([row[i] for row in m for i in range(n - 1)])
    # A fixed-point free permutation of labels leaves the reconstructed map unchanged.
    assert matmul([r[1:] + r[:1] for r in matmul(m, g)], h[1:] + h[:1]) == m


def symbolic_frames(n):
    # At the identity, d_i independent, off-diagonal differential coefficient
    # d_j-d_i. Its product has a unique leading monomial with unit coefficient.
    lead, sign = [0] * n, 1
    for i, j in permutations(range(n), 2):
        lead[min(i, j)] += 1
        sign *= 1 if j < i else -1
    assert lead == [2 * (n - i - 1) for i in range(n)] and abs(sign) == 1


def charts():
    symbolic_three()
    symbolic_frames(6)
    for p in (0, 2, 3, 5, 7, 11, 13, 17, 101):
        Jet.p = p
        degree_two()
        degree_three()
        segre()
        projection()
        frames(6)
        print("chart and inverse checks", "Q" if p == 0 else "F_%d" % p)


def dimensions():
    counts = 0
    for m in range(2, 421):
        for n in range(m + 1, 421 // m + 1):
            if gcd(m, n) != 1:
                continue
            N, h = m * n, m * m + n * n - 2
            q = (m - 1) * (n - 1)
            d = N * q
            r = N * N - 1 - h - d
            j, delta = divmod(N - 1, m * m)
            assert r == N * (m + n - 1) - h - 1
            assert r + delta == (N * m - j * m * m - m * m) + (N * n - n * n)
            assert (n - j) >= 1 and delta >= 0
            assert (N * N + 1) - (m * m + 1) - (n * n + 1) == (m * m - 1) * (n * n - 1) - 2
            assert N * N - 1 - h == (m * m - 1) * (n * n - 1)
            # Generic rank for the j simultaneous A-linear cut equations.
            # On the first m^2*j slots choose the m by (m*j) matrix units.
            assert len(set(product(range(m), range(m * j)))) == N - 1 - delta
            R = N * (m + n - 2) - h
            assert R + d + h + N + 1 == N * N + 1
            models = [(N * (N - 1) - 1, 2 * N + 1)]
            if N % 2:
                models.append((N * (N - 1) // 2, N * (N + 3) // 2))
            for z, b in models:
                assert z + b - r == d + h + N + 1 and z - (N - 1) + b == N * N + 1
                s = max(0, r + delta - b)
                assert z + delta + b + s - (r + delta) == d + h + N + 1 + s
                if N % 2 and b == N * (N + 3) // 2:
                    assert s == 0
            if N % 2:
                fm, fn = (4 if m == 3 else (m - 1) * (m - 2) // 2), (n - 1) * (n - 2) // 2
                gain = (m * m - 1) * (n * n - 1) - 2
                assert (m * m + 1 - fm) + (n * n + 1 - fn) + gain == N * N + 1 - fm - fn
                assert m + n - 1 <= N // 2
                if fm + fn <= N + 1:
                    assert b >= r + delta and gain >= 0
            if N == 6:
                assert (R, r, delta, d, h) == (7, 12, 1, 12, 11)
                assert (R + 29) + 1 == 24 + 13 == 37
                assert h + 3 + 4 == 18 and d + 18 == 30
                assert (2 * N * N - h, N * N + 1, m * m + n * n + 2) == (61, 37, 15)
                assert R + 18 == 3 + 4 + 18
            counts += 1
    assert counts == 521
    print("coprime dimension checks through product 420:", counts)


def stable_five():
    # Oriented edges always in lexicographic order.
    edges = list(combinations(range(5), 2))

    def sign(g):
        return (-1) ** sum(g[i] > g[j] for i, j in edges)

    def unit(n, j):
        return [int(i == j) for i in range(n)]

    def lin(*coeff_vec):
        return [
            sum(a * x for (a, _), x in zip(coeff_vec, row))
            for row in zip(*(v for _, v in coeff_vec))
        ]

    def half(v):
        assert not any(x % 2 for x in v)
        return [x // 2 for x in v]

    def cyc(g):
        es = set(zip(g, g[1:] + g[:1]))
        return [int((i, j) in es) - int((j, i) in es) for i, j in edges]

    def act(g, v):
        a = [0] * 10
        for (i, j), x in zip(edges, v):
            l, r = g[i], g[j]
            a[edges.index(tuple(sorted((l, r))))] = x if l < r else -x
        return a

    def bd5(v):
        a = [0] * 5
        for (i, j), x in zip(edges, v):
            a[i] += x
            a[j] -= x
        return a

    def cut(u):
        return [u[i] - u[j] for i, j in edges]

    def Wcoord(x):
        assert not any(bd5(x))
        return [x[l] for l, (_, j) in enumerate(edges) if j < 4]

    z, e = [0] * 10, [unit(10, i) for i in range(10)]
    u0 = [0] * 5
    verts = [unit(5, i) for i in range(5)]
    tr = [cyc([i, j, 4]) for i, j in edges if j < 4]
    assert bareiss([Wcoord(t) for t in tr]) == 1
    columns = []
    for i, j in edges:
        rem = [r for r in range(5) if r not in (i, j)]
        columns.append(lin((sign([i, j] + rem), cyc(rem))))

    def H(b):
        return lin(*zip(b, columns))

    for v in verts:
        assert H(cut(v)) == z
    for b in e:
        assert H(H(b)) == lin((5, b), (-1, cut(bd5(b))))
        for g in adjacent(5):
            assert H(act(g, b)) == lin((sign(g), act(g, H(b))))
    assert sparse_smith(
        [dict((i, x) for i, x in enumerate(Wcoord(c)) if x) for c in columns]
    ) == (6, ())
    assert sparse_smith(
        [dict((i, x) for i, x in enumerate(cut(t)) if x) for t in verts[:4]]
    ) == (4, ())
    assert cut([1] * 5) == z
    v = cyc(list(range(5)))
    assert lin((1, v), (1, act([4, 1, 3, 2, 0], v)), (1, act([0, 2, 4, 3, 1], v))) == cyc(
        [1, 2, 4]
    )
    pens = [set(), set()]

    def oriented(x):
        return min(tuple(x), tuple(-a for a in x))

    for g in permutations(range(5)):
        pens[int(sign(g) < 0)].add(oriented(act(g, v)))
    assert len(pens[0] | pens[1]) == 12
    for parity, orbit in enumerate(pens):
        assert len(orbit) == 6 and abs(bareiss([Wcoord(c) for c in sorted(orbit)])) == 1
        for g in adjacent(5):
            assert {oriented(act(g, c)) for c in orbit} == pens[1 - parity]
    # The signed line stabilizer has five rotations and five reflections.
    stabilizer = [g for g in permutations(range(5)) if oriented(act(g, v)) == oriented(v)]
    assert len(stabilizer) == 10 and all(sign(g) == 1 for g in stabilizer)
    assert sum(act(g, v) == v for g in stabilizer) == 5
    for g in stabilizer:
        if act(g, v) != v:
            assert cycle_type(g) == (1, 2, 2)
    # Reflection action on J omitting its fixed vertex is two regular pairs.
    rev = [0, 4, 3, 2, 1]
    assert act(rev, v) == [-a for a in v]
    assert sorted([tuple(sorted((i, rev[i]))) for i in range(1, 5)]) == [
        (1, 4),
        (1, 4),
        (2, 3),
        (2, 3),
    ]

    def quotient(b, c):
        return half(lin((1, c), (1, H(b)))), half(lin((1, c), (-1, H(b))))

    def phi(b, c, a):
        return lin((2, c), (1, H(a))), b, lin((1, H(c)), (2, a))

    lbasis = [(b, H(b)) for b in e] + [(z, lin((2, c))) for c in tr]
    pirows, phicols = [], []
    for b, c in lbasis:
        x, y = quotient(b, c)
        pirows.append({i: a for i, a in enumerate(Wcoord(x) + Wcoord(y)) if a})
        for g in adjacent(5):
            assert quotient(act(g, b), act(g, c)) == (act(g, y), act(g, x))
    assert sparse_smith(pirows) == (12, ())
    for t in verts[:4]:
        assert quotient(cut(t), z) == (z, z)
    for b, c, a in [(b, c, z) for b, c in lbasis] + [(z, z, a) for a in e]:
        w, b1, bp = phi(b, c, a)
        cc = lin((1, H(bp)), (-2, w))
        aa = half(lin((1, bp), (-1, H(cc))))
        assert (b1, cc, aa) == (b, c, a)
        phicols.append(Wcoord(w) + b + half(lin((1, bp), (-1, H(H(b))))))
        for g in adjacent(5):
            assert phi(act(g, b), act(g, c), lin((-1, act(g, a)))) == (
                act(g, w),
                act(g, b),
                lin((-1, act(g, bp))),
            )
    assert abs(bareiss(phicols)) == 1

    def shear(b, bp, u):
        v = lin((1, u), (-1, bd5(b)))
        t = lin((1, b), (1, cut(v)))
        return half(lin((1, t), (1, bp))), half(lin((1, t), (-1, bp))), v

    basis = [(b, H(H(b)), u0) for b in e] + [(z, lin((2, a)), u0) for a in e]
    basis += [(z, cut(u), u) for u in verts]
    out = []
    for b, bp, u in basis:
        a, c, v = shear(b, bp, u)
        out.append(a + c + v)
        assert b == lin((1, a), (1, c), (-1, cut(v))) and bp == lin((1, a), (-1, c))
        assert u == lin((1, v), (1, bd5(b)))
        for g in adjacent(5):
            assert shear(act(g, b), lin((-1, act(g, bp))), [u[i] for i in inverse(g)]) == (
                act(g, c),
                act(g, a),
                [v[i] for i in inverse(g)],
            )
    assert abs(bareiss(out)) == 1
    print("auxiliary degree-five comparison: ranks 16, 26, 31 and both integral shears")


def factorization_six():
    # Test the bilinear factorization in Proposition 6.1 at x=z, y=1.
    # P=M2 tensor V where V consists of 3-by-3 matrices annihilated
    # by two trace functionals. Q=1 tensor M3. The 8 linear constraints
    # on y in zy in P must have kernel scalars. Choose z by exact search.
    from random import Random

    rng = Random(629)
    for p in [0, 2, 3, 5, 7, 11, 13]:

        def ok(t):
            return t % p if p else t

        for _ in range(500):
            # Tr(M)=Tr(C M)=0 for C a cyclic permutation.
            def block():
                a = [[rng.randrange(p or 5) for j in range(3)] for i in range(3)]
                a[2][2] = -a[0][0] - a[1][1]
                a[2][0] = -a[0][1] - a[1][2]
                return a

            blocks = [block() for _ in range(4)]
            z = [
                [blocks[2 * (i // 3) + j // 3][i % 3][j % 3] for j in range(6)]
                for i in range(6)
            ]
            if not ok(bareiss(z)):
                continue
            constraints = []
            for a in blocks:
                for s in (0, 1):
                    row = [a[(j - s) % 3][i] for i, j in product(range(3), repeat=2)]
                    assert row[0] + row[4] + row[8] == 0
                    constraints.append(row[:8])
            if ok(bareiss(constraints)):
                break
        else:
            raise AssertionError(p)
    print(
        "six-dimensional tensor-subgroup factorization: full differential on the quotient chart"
    )


def dimension_extras():
    def f(i):
        return {2: 3, 3: 4}.get(i, (i - 1) * (i - 2) // 2)

    for m, n in [(2, 3), (2, 5), (3, 5), (3, 7), (5, 7)]:
        N = m * n
        h = m * m + n * n - 2
        r = N * (m + n - 1) - h - 1
        delta = (N - 1) % (m * m)
        b = N * (N + 3) // 2 if N % 2 else 2 * N + 1
        spare = N * N + 1 - f(m) - f(n)
        diff = (m * m - 1) * (n * n - 1) - 2
        assert spare == diff + (m * m + 1 - f(m)) + (n * n + 1 - f(n))
        if N == 10:
            assert r + delta - b == 12
        else:
            assert b >= r + delta and f(m) + f(n) <= N + 1
        if N == 15:
            assert spare == 216 and r == 72 and f(m) + f(n) == 10 and spare >= 25
        if N in (21, 35):
            assert diff == {21: 382, 35: 1150}[N]
    for a in range(2, 21):
        for b in range(a + 1, 421 // a + 1):
            if gcd(a, b) == 1:
                u = pow(a, -1, b)
                v = (a * b + 1 - a * u) // b
                assert 1 <= v <= a and a * u + b * v == a * b + 1
                assert a * (u - 1) + b * (v - 1) == (a - 1) * (b - 1)
                u = pow(a * a, -1, b * b)
                v = (a * a * b * b + 1 - a * a * u) // (b * b)
                assert 1 <= v <= a * a and a * a * u + b * b * v == (a * b) ** 2 + 1
                assert a * a * (u - 1) + b * b * (v - 1) == (a * a - 1) * (b * b - 1)
                if a >= 5 and a % 2 and b % 2:
                    assert (f(a) + f(b) <= a * b + 1) == ((b - a) ** 2 <= 3 * (a + b) - 2)


def etale_tests():
    """Degree-six field E: split A and B, nonsplit eigenline algebra."""
    for p in (2, 3, 5, 7):
        Jet.p = p

        # Direct irreducibility check: a reducible sextic has a factor
        # of degree at most three. Coefficients are in ascending order.
        def multiple(f, g):
            a = list(f)
            for i in range(len(a) - 1, len(g) - 2, -1):
                s = a[i]
                for j, c in enumerate(g):
                    a[i - len(g) + 1 + j] = (a[i - len(g) + 1 + j] - s * c) % p
            return not any(a)

        divisors = [v + (1,) for d in (1, 2, 3) for v in product(range(p), repeat=d) if v[0]]
        f = next(
            v + (1,)
            for v in product(range(p), repeat=6)
            if v[0] and all(not multiple(v + (1,), g) for g in divisors)
        )

        def mul(a, b):
            c = [0] * 11
            for i, x in enumerate(a):
                for k, y in enumerate(b):
                    c[i + k] += x * y
            for i in range(10, 5, -1):
                for k in range(6):
                    c[i - 6 + k] -= f[k] * c[i]
            return tuple(y % p for y in c[:6])

        basis = [tuple(int(i == j) for i in range(6)) for j in range(6)]

        def power(a, s):
            v = basis[0]
            while s:
                if s % 2:
                    v = mul(v, a)
                a = mul(a, a)
                s //= 2
            return v

        def trace(a):
            return sum(mul(a, e)[i] for i, e in enumerate(basis)) % p

        pairing = [[trace(mul(a, b)) for b in basis] for a in basis]
        assert bareiss(pairing) % p
        inv = inverse_matrix(pairing)
        x, y = basis[:2], basis[::2]
        assert [mul(a, b) for b in y for a in x] == basis

        def dual(i):
            return tuple(r[i].v for r in inv)

        k, l = dual(4), dual(5)
        for i in range(p + 1):
            c = l if i == p else tuple((u + i * v) % p for u, v in zip(k, l))
            assert any(c)
            ci = power(c, p**6 - 2)
            assert mul(c, ci) == basis[0]
            xx = [mul(c, a) for a in x]
            yy = [mul(ci, b) for b in y]
            assert [mul(a, b) for b in yy for a in xx] == basis
            assert not any(trace(mul(a, b)) for a in xx for b in y[:2])
        print("nonsplit E/F_%d, modulus %s, %d projective kernel points" % (p, f, p + 1))


def symbolic_jacobians():
    # A polynomial is the dictionary exponent tuple -> integer coefficient.
    z = (0, 0, 0)
    one = {z: 1}
    p, q, w = [{tuple(int(i == j) for i in range(3)): 1} for j in range(3)]

    def dif(a, b):
        return addto(dict(a), b, -1)

    def prod(*terms):
        a = one
        for t in terms:
            b = {}
            for i, x in a.items():
                for j, y in t.items():
                    inc(b, tuple(r + s for r, s in zip(i, j)), x * y)
            a = b
        return a

    def der(a, i):
        result = {}
        for exponent, c in a.items():
            e = list(exponent)
            v = e[i]
            e[i] -= 1
            inc(result, tuple(e), c * v)
        return result

    r = dif(dif(one, p), q)
    e2 = addto(addto(prod(p, q), prod(q, r)), prod(p, r))
    e3 = prod(p, q, r)
    vand = prod(dif(p, q), dif(p, r), dif(q, r))
    assert dif(prod(der(e2, 0), der(e3, 1)), prod(der(e2, 1), der(e3, 0))) == vand
    # Jacobian in (w,l) of (s,l*s*w), s=l^2*w*(1-w)/(p*q*r):
    # the remaining numerator after extracting s^2/(1-w) is -1.
    t = prod(w, dif(one, w))
    assert dif(prod(w, der(t, 2)), addto(dict(t), t)) == dif({}, w)
    assert len(vand) > 0 and 1 in map(abs, vand.values())
    print("integral polynomial and Jacobian identities in the degree-three chart")


def product_fifteen():
    # Split L=k^3 and M=k^5. U,V are evaluation spaces of linear polynomials.
    # x_ij = a_i+j b_i, y_ij = c_j+i d_j, a_0=c_0=1.
    from random import Random

    rng = Random(15)
    for p in [0, 11, 13, 17, 101]:
        Jet.p = p
        for trial in range(2000):
            t = [rng.randrange(p or 17) for _ in range(14)]
            xco, yco = [1] + t[:5], [1] + t[5:]
            linear = []
            for i, j in product(range(3), range(5)):
                x, y = xco[2 * i] + j * xco[2 * i + 1], yco[2 * j] + i * yco[2 * j + 1]
                if not (x % p and y % p if p else x and y):
                    break
                row = [0] * 16
                row[2 * i : 2 * i + 2] = [y, y * j]
                row[6 + 2 * j : 8 + 2 * j] = [-x, -x * i]
                assert sum(v * w for v, w in zip(row, xco + yco)) == 0
                linear.append(row[1:])
            if len(linear) != 15:
                continue
            h = bareiss(linear)
            if h % p if p else h:
                break
        else:
            raise AssertionError(p)
        z = variables(t)
        a, b = [Jet(1)] + z[:5], [Jet(1)] + z[5:]
        out = [
            (a[2 * i] + j * a[2 * i + 1]) / (b[2 * j] + i * b[2 * j + 1])
            for i, j in product(range(3), range(5))
        ]
        assert out[0] == 1
        jacobian(out[1:])
        # The unique vector in the intersection is recovered by the kernel.
        lhs, rhs = [], []
        for q, (i, j) in zip(out, product(range(3), range(5))):
            row = [Jet(0)] * 16
            row[2 * i : 2 * i + 2] = [Jet(1), Jet(j)]
            row[6 + 2 * j : 8 + 2 * j] = [-q, -q * i]
            lhs.append(row[1:])
            rhs.append(-row[0])
        assert on_vector(inverse_matrix(lhs), rhs) == (a + b)[1:]
    print("degree-fifteen product chart and inverse, including Jacobians")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for degree in list(range(2, 12)) + [13]:
        lattices(degree)
    controls()
    census()
    dimensions()
    dimension_extras()
    stable_five()
    factorization_six()
    charts()
    symbolic_jacobians()
    etale_tests()
    product_fifteen()
    print("PASS: finite subgroup, cohomology, lattice, dimension and chart checks.")
    print("Descent and rationality are proved in the paper, outside these checks.")
