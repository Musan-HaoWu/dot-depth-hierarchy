"""Finite tests of uniform tree splitting. Run with python3 check_splitting.py.

X_p = {0,...,p} records unary lengths exactly below p-1, then only parity.
Products add lengths. The order compares capped lengths, so H_p = p.
"""
from collections import Counter
from itertools import product
from random import Random


def pi(p, x):
    return x if x < p-1 else p-1 + (x-(p-1)) % 2


def rank(p, x):
    return min(x, p-1)


def cuts_through(limit):
    """Check all projections and tabulate every allowed one-step cut."""
    cuts = {}
    for p in range(1, limit+1):
        for b, c in product(range(p+1), repeat=2):
            for s in range(1, p+1):
                assert pi(s, pi(p, b)) == pi(s, b)
                assert pi(s, pi(p, b+c)) == pi(s, pi(s, b)+pi(s, c))
                if rank(p, b) <= rank(p, c):
                    assert rank(s, pi(s, b)) <= rank(s, pi(s, c))
            if p == 1:
                continue
            q = p-1
            for w in range(p+1):
                if rank(p, b+c) > rank(p, w):
                    continue
                choices = [(a, d) for a, d in product(range(p), repeat=2)
                           if pi(q, a+d) == pi(q, w)
                           and rank(q, a) >= rank(q, pi(q, b))
                           and rank(q, d) >= rank(q, pi(q, c))]
                assert choices, (p, b, c, w)
                cuts[p, b, c, w] = choices
    return cuts


def check_tree(rho, m, u, v, cuts, rng, count):
    # A long spine and one random side branch at every internal node.
    nodes = [(-1, rank(m, u+v))]
    for _ in range(m+3):
        parent, r = len(nodes)-1, nodes[-1][1]
        nodes.extend([(parent, rng.randrange(r, m)), (parent, min(r+1, m-1))])

    H = len({rank(rho, x) for x in range(rho+1)})
    bound = rho + 2*H - 1
    assert H == rho and m >= bound
    states = {-1: (m, u, v, [(pi(rho, u), pi(rho, v))])}
    peak = 0
    for node, (parent, r) in enumerate(nodes):
        # Keep distinct representatives of the top class, including repetitions.
        slots = [r, r] if r < m-1 else [m-1, m, m-1]
        p, b, c, above = states[parent]
        initial = p
        while True:
            rb, rc = rank(rho, b), rank(rho, c)
            assert p+rb+rc >= bound and p > rho
            pairs = [rng.choice(cuts[p, b, c, pi(p, x)]) for x in slots]
            rises = [(a, d) for a, d in pairs if rank(rho, a)+rank(rho, d) > rb+rc]
            if not rises:
                break
            b, c = rng.choice(rises)
            p -= 1
            count['strict anchor updates'] += 1
        out = [(pi(rho, a), pi(rho, d)) for a, d in pairs]
        # Check the conclusion directly, including both directions at this node.
        for x, (y, z) in zip(slots, out):
            assert pi(rho, y+z) == pi(rho, x)
            for a, d in above + out:
                assert rank(rho, a) <= rank(rho, y) and rank(rho, d) <= rank(rho, z)
        states[node] = (p, b, c, out)  # reuse the last anchors for both children
        peak = max(peak, m-p)
        count['slots split'] += len(slots)
        count['nodes with several updates'] += initial-p > 1
    assert peak <= 2*(H-1)
    count['branching trees'] += 1
    count['trees reaching the last cut at rho+1'] += m-peak == rho+1 and H > 1


def greedy_trap():
    # At m=8, 8 and 7 are equivalent slots above 0+0. At rho=3 they project
    # to 2 and 3. The first target cut 1+1 cannot be extended to its sibling.
    assert rank(8, 8) == rank(8, 7) and (pi(3, 8), pi(3, 7)) == (2, 3)
    assert pi(3, 1+1) == 2
    assert not any(pi(3, a+b) == 3 and rank(3, a) == rank(3, b) == 1
                   for a, b in product(range(4), repeat=2))
    assert rank(3, 2) == rank(3, 3)  # valid simultaneous cuts 2+0 and 3+0


if __name__ == '__main__':
    rng, count = Random(178), Counter()
    cuts = cuts_through(15)
    count['one-step cut premises'] = len(cuts)
    for rho in range(1, 6):
        for m in (3*rho-1, 3*rho):  # exact threshold and one level above
            for u, v in product(range(m+1), repeat=2):
                check_tree(rho, m, u, v, cuts, rng, count)
    assert count['nodes with several updates'] and count['trees reaching the last cut at rho+1']
    greedy_trap()
    for label, amount in count.items():
        print(label, amount)
    print('greedy counterexample 1')
    print('PASS')
