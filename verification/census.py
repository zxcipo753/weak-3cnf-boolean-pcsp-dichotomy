"""Exhaust all templates of minimal obstructions and their bounded-width tests."""
from collections import Counter
from functools import lru_cache
from itertools import product
from ternary import (CUBE, allowed, apply_table, bit, canonical_classes, clauses,
                     count_bits, dual, generators, members, nonunate, query, solve)

LOW = frozenset((0xea, 0xec, 0xf8))
HIGH = frozenset(dual(f, 3) for f in LOW)
K = allowed((41, 1)) & allowed((22, 7))
AT = sum((count_bits(x & 7) > count_bits(x >> 3)) << x for x in range(32))


@lru_cache(None)
def passes_at(pair):
    r, b = pair
    return all(apply_table(AT, rows) != b for rows in product(members(r), repeat=5))


@lru_cache(None)
def directions(n, p):
    result = []
    for i in range(n):
        for x in range(1 << n):
            if not bit(x, i):
                lower, upper = (1 << x), (1 << (x | (1 << i)))
                result.append((upper, lower) if i < p else (lower, upper))
    return tuple(result)


def max_certificates(cases, n):
    # Input permutations preserve every constraint. All sign partitions are
    # represented by their number p of increasing inputs; dummies can use either sign.
    full = (1 << n) - 1
    base = tuple(set(c for k in cases for c in clauses(k, (n,), False)))
    values = []
    for forced_value in (0, 1):
        for size in range(1, n+1):
            for p in range(1, n+1):
                favorable = ((1 << p) - 1) if forced_value else (full ^ ((1 << p) - 1))
                least = full ^ favorable
                forbid = sum(1 << x for x in range(full+1) if count_bits(x ^ least) <= size)
                ones = (1 << full) | (0 if forced_value else forbid)
                zeros = 1 | (forbid if forced_value else 0)
                if ones & zeros:
                    continue
                if solve(base + directions(n, p), ones, zeros) is not None:
                    break
            else:
                values.append(size)
                break
    return tuple(values)


def check(list_choices=False):
    classes = canonical_classes()
    assert tuple(map(len, generators())) == (4, 4, 4, 16)
    assert sum(map(len, classes.values())) == 1024 and len(classes) == 14
    summary = Counter()
    for i,(ts, family) in enumerate(classes.items()):
        rep = family[0]
        f = nonunate(rep)
        if f is not None:
            assert all(apply_table(f, rows) != b for r,b in rep for rows in product(members(r),repeat=5))
        assert (ts - LOW - HIGH <= K or {dual(f,3) for f in ts - LOW - HIGH} <= K)
        low, high, at = LOW <= ts, HIGH <= ts, all(passes_at(k) for k in rep)
        easy = low or high or at
        missing = next((k for k in range(1,5) if query(rep,(k,k+1),True) is None), None)
        assert (missing is None) == easy
        summary['nonunate' if f is not None else 'unate'] += len(family)
        summary['P' if easy else 'hard'] += len(family)
        if f is not None:
            assert low or high
            summary['nonunate_AT'] += len(family)*at
        certs = None if f is not None else [max_certificates(rep,n) for n in range(3,8)]
        print(i, len(family), 'AT,L,H:', int(at), int(low), int(high), 'missing k:', missing,
              'nonunate:', hex(f) if f is not None else '-', 'C0,C1:', certs)
    assert dict(summary) == {'P':328, 'hard':696, 'unate':960, 'nonunate':64, 'nonunate_AT':32}
    print(dict(summary))
    if list_choices:
        for i,(ts,family) in enumerate(classes.items()):
            for pairs in family:
                print('choice',*pairs,'class',i,'AT',all(passes_at(k) for k in pairs),
                      'one-third',LOW<=ts,'two-thirds',HIGH<=ts)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--list', action='store_true', help='print all 1024 choices with their class and families')
    check(parser.parse_args().list)
