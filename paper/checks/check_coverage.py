"""Finite checks for the rank, block and idempotent-node arguments in section 7.

Run with python3 check_coverage.py. The node test starts at the right side
of the bounded split, allowing arbitrary demands below each local bound.
It checks the resulting product inequality and existence of a single
observation in the common color fibre. No dot-depth quotients, splitting
theorem or Simon tree construction are assumed to be verified here.
"""
from collections import Counter
from itertools import product
from random import Random


def table(elements, multiply):
    # The first element is the identity.
    return {x: {y: multiply(x, y) for y in elements} for x in elements}


def fold(B, word):
    result = next(iter(B))
    for x in word:
        result = B[result][x]
    return result


def examples():
    # All labelled monoids on <= 3 elements with prescribed unit 0.
    for n in range(1, 4):
        for entries in product(range(n), repeat=(n-1)**2):
            B = table(range(n), lambda x, y: x+y if x*y == 0
                      else entries[(x-1)*(n-1)+y-1])
            if all(B[B[x][y]][z] == B[x][B[y][z]] for x, y, z in product(B, repeat=3)):
                yield B
    # The full transformation monoid of two points, in reading order.
    yield table(((0, 1), (0, 0), (1, 1), (1, 0)), lambda x, y: tuple(y[i] for i in x))


def check_monoid(B, counts):
    unit, b = next(iter(B)), len(B)
    assert all(B[x][unit] == B[unit][x] == x for x in B)
    assert all(B[B[x][y]][z] == B[x][B[y][z]] for x, y, z in product(B, repeat=3))
    rank = {x: b+1-len(set(B[x].values())) for x in B}
    for x, y in product(B, repeat=2):
        assert b >= rank[B[x][y]] >= max(rank[x], rank[y]) >= 1
        if x != y and B[y][y] == B[x][y] == B[y][x] == y:
            assert rank[y] > rank[x]
            counts['strict rank increases'] += 1
        counts['rank comparisons'] += 1
    counts['monoids'] += 1
    counts['noncommutative monoids'] += any(B[x][y] != B[y][x] for x, y in product(B, repeat=2))

    # Independently enumerate all possible suffix states of words avoiding
    # every nonempty idempotent interval. No such word can reach length s.
    states = {frozenset()}
    for _ in range(2**b):
        nxt = set()
        for state, x in product(states, B):
            values = frozenset([x] + [B[y][x] for y in state])
            if all(B[g][g] != g for g in values):
                nxt.add(values)
        states = nxt
        if not states:
            break
    assert not states


def mark(B, word, lo, hi):
    suffix = {}
    for j in range(lo, hi):
        x = word[j]
        suffix = {B[y][x]: start for y, start in suffix.items()}
        suffix[x] = j
        for g, start in suffix.items():
            if B[g][g] == g:
                return start, j+1
    raise AssertionError('no idempotent interval')


def decompose(B, word, counts, marks=None):
    """All intervals are half-open. Return the pieces and the paired ends."""
    n, b = len(word), len(B)
    s = 2**b
    if marks is None:
        marks = [mark(B, word, i*s, (i+1)*s) for i in range(n//s)]
    assert len(marks) == n//s
    colors = []
    for i, (a, c) in enumerate(marks):
        assert i*s <= a < c <= (i+1)*s
        g = fold(B, word[a:c])
        assert B[g][g] == g
        colors.append(g)

    last = {g: j for j, g in enumerate(colors)}
    used, blocks, i = set(), [], 0
    while i < len(marks):
        g = colors[i]
        j = last[g]
        assert i <= j and g not in used
        used.add(g)
        a, c = marks[i]
        d, f = marks[j]
        if i == j or c == d:
            assert j-i <= 1
            counts['coincident marks' if i == j else 'touching marks'] += 1
        else:
            assert 0 < c-a <= s and 0 < f-d <= s and c < d
            assert fold(B, word[a:c]) == fold(B, word[d:f]) == g
            outside = a-i*s + (j+1)*s-f
            assert outside + (c-a) + 1 + (f-d) <= 2*s+1
            blocks.append((a, c, d, f, g))
            counts['paired blocks'] += 1
        i = j+1
    assert len(used) <= b

    pieces, pos = [], 0
    for a, c, d, f, g in blocks:
        assert pos <= a
        pieces.extend((j, j+1) for j in range(pos, c))
        pieces.append((c, d))
        pos = d
    pieces.extend((j, j+1) for j in range(pos, n))
    assert len(pieces) <= b*(2*s+1)+s
    assert len(pieces) == n - sum(d-c-1 for _, c, d, _, _ in blocks)
    assert [i for start, stop in pieces for i in range(start, stop)] == list(range(n))
    counts['sequences'] += 1
    counts['maximum length'] = max(n, counts['maximum length'])
    return pieces, blocks


def check_words(B, rng, counts):
    s = 2**len(B)
    limit = len(B)*(2*s+1)+s
    unit = next(iter(B))
    for length in range(7):
        for word in product(B, repeat=length):
            decompose(B, word, counts)
    for length in (s-1, s, s+1, 2*s-1, 2*s, 2*s+1, limit-1, limit, limit+1, 40*limit):
        decompose(B, rng.choices(list(B), k=length), counts)
    # Force touching marks, then a one-entry middle. Force both ends of
    # length s and verify that the last matching group is used.
    word = [unit]*(3*s)
    assert not decompose(B, word[:2*s], counts, [(s-1, s), (s, s+1)])[1]
    assert decompose(B, word[:2*s], counts, [(s-1, s), (s+1, s+2)])[1] == [
        (s-1, s, s+1, s+2, unit)]
    assert decompose(B, word, counts, [(0, s), (s, 2*s), (2*s, 3*s)])[1] == [
        (0, s, 2*s, 3*s, unit)]


def check_coverage(rng, counts):
    # Ordered monoid of nonempty subsets of {1,a,b}, where ax=a and bx=b.
    # Bit masks 1,2,4 encode the three singleton sets. At a fixed idempotent
    # color e take Q(e)=7 and R_e the proper fibre of all sets containing a.
    B = table(range(1, 8), lambda x, y: (x & 6) | (y if x & 1 else 0))
    check_monoid(B, counts)
    assert B[2][4] != B[4][2]
    fibre = (2, 3, 6, 7)
    below = {g: [x for x in B if x & g == x] for g in B}
    trigger = {g: B[B[g][7]][g] for g in fibre}
    for x, y in product(fibre, repeat=2):
        assert B[x][y] in fibre
        for a, b in product(below[x], below[y]):
            assert B[a][b] in below[B[x][y]]
    for g in fibre:
        assert B[g][g] == g and trigger[g] in fibre
        for a, w, b in product(below[g], B, below[g]):
            demand = fold(B, (a, w, b))
            assert demand in below[trigger[g]]
            counts['local sandwiches'] += 1
            counts['sandwiches needing enlargement'] += demand not in below[g]
    assert counts['sandwiches needing enlargement'] > 0

    # A nonempty middle has color e. The empty product could have color 1
    # instead: model this using the color monoid {1,e} with e absorbing.
    C = table((1, 0), min)
    assert fold(C, ()) != 0
    s = 2**len(B)
    limit = len(B)*(2*s+1)+s
    words = [[3]*(3*s) + [2]*(3*s) + [6]*(3*s),
             [3]*(limit*64), [2]*(2*s+1)]
    words.extend(rng.choices(fibre, k=rng.randrange(3, 2*limit)) for _ in range(150))
    for word in words:
        pieces, blocks = decompose(B, word, counts)
        middle = {c: d for _, c, d, _, _ in blocks}
        ends = {a: (f, g) for a, _, _, f, g in blocks}
        # Pick an arbitrary legal demand on each piece of the one split.
        demands = []
        for lo, hi in pieces:
            if lo in middle:
                assert hi == middle[lo] and fold(C, [0]*(hi-lo)) == 0
                demands.append(rng.choice(below[7]))
            else:
                assert hi == lo+1
                demands.append(rng.choice(below[word[lo]]))
        # Independently assemble one observation for the entire product.
        observations, i = [], 0
        while i < len(word):
            if i in ends:
                i, g = ends[i]
                observations.append(trigger[g])
            else:
                observations.append(word[i])
                i += 1
        g = fold(B, observations)
        assert g in fibre and fold(B, demands) in below[g]
        counts['idempotent nodes'] += 1

    # Distinct old supersets can occupy the two ends of the same block.
    # In the powerset of C3, {0,1} is not idempotent but its square is.
    old = {0}
    left, right = {0, 1}, {0, 2}
    power = {(x+y) % 3 for x in left for y in left}
    assert old <= left and old <= right and left != right
    assert power != left and old <= power == {(x+y) % 3 for x in power for y in power}
    assert B[3][3] == 3 and trigger[3] == 7


if __name__ == '__main__':
    rng, counts = Random(178), Counter()
    for monoid in examples():
        check_monoid(monoid, counts)
        check_words(monoid, rng, counts)
    check_coverage(rng, counts)
    for name, amount in counts.items():
        print(name, amount)
    print('PASS')

