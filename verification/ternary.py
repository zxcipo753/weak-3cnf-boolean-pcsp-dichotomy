"""Boolean cubes, minimal Schaefer failures, and exact polymorphism constraints.

Tuple and truth-table bits have little-endian coordinate numbering. A relation
is a mask of allowed tuples. A pair (R,b) forbids the single weak tuple b.
"""
from functools import lru_cache
from itertools import combinations, permutations, product

CUBE = range(8)
PERMS = tuple(permutations(range(3)))


def members(mask):
    return tuple(x for x in CUBE if mask & (1 << x))


def permute(x, pi):
    return sum(((x >> s) & 1) << t for t, s in enumerate(pi))


def canonical(rows, target):
    return min((sum(1 << permute(x, p) for x in rows), permute(target, p))
               for p in PERMS)


def basic_image(rows, op):
    if op == 0:
        return rows[0] & rows[1] & rows[2]
    if op == 1:
        return rows[0] | rows[1] | rows[2]
    a, b, c = rows
    return ((a & b) | (b & c) | (c & a)) if op == 2 else a ^ b ^ c


@lru_cache(None)
def generators():
    groups = []
    for op in range(4):
        found = set()
        for size in range(1, 4):
            for rows in combinations(CUBE, size):
                images = {basic_image(triple, op) for triple in product(rows, repeat=3)}
                smaller = {basic_image(triple, op) for r in rows for triple in
                           product((x for x in rows if x != r), repeat=3)}
                for b in images - smaller - set(rows):
                    found.add(canonical(rows, b))
        groups.append(tuple(sorted(found)))
    return tuple(groups)


def apply_table(f, rows):
    return sum(((f >> sum(((r >> j) & 1) << i for i, r in enumerate(rows))) & 1) << j
               for j in range(3))


@lru_cache(None)
def allowed(pair):
    r, b = pair
    triples = list(product(members(r), repeat=3))
    return frozenset(f for f in range(128, 256, 2)
                     if all(apply_table(f, rows) != b for rows in triples))


def canonical_classes():
    classes = {}
    for pairs in product(*generators()):
        types = frozenset.intersection(*(allowed(pair) for pair in pairs))
        classes.setdefault(types, []).append(pairs)
    return classes


def count_bits(x):
    return bin(x).count("1")


def bit(x, j):
    return (x >> j) & 1


@lru_cache(None)
def clauses(pair, blocks, symmetric):
    """Table variables index ordinary bit vectors, or counts in each block."""
    mask, target = pair
    rows = members(mask)
    if symmetric:
        totals = {(0, 0, 0)}
        sums = {0: totals}
        for size in range(1, max(blocks) + 1):
            totals = {tuple(v[j] + bit(r, j) for j in range(3))
                      for v in totals for r in rows}
            sums[size] = totals
        strides, stride = [], 1
        for k in blocks:
            strides.append(stride)
            stride *= k + 1
        columns = (tuple(sum(a[j] * weight for a, weight in zip(record, strides))
                         for j in range(3)) for record in product(*(sums[k] for k in blocks)))
    else:
        columns = (tuple(sum(bit(r, j) << i for i, r in enumerate(record)) for j in range(3))
                   for record in product(rows, repeat=sum(blocks)))
    result = set()
    for triple in columns:
        pos = sum(1 << x for x in {triple[j] for j in range(3) if not bit(target, j)})
        neg = sum(1 << x for x in {triple[j] for j in range(3) if bit(target, j)})
        if not pos & neg:
            result.add((pos, neg))
    return tuple(sorted(result))


def solve(cnf, ones=0, zeros=0):
    """Exact DPLL with simultaneous unit propagation. Return a model or None."""
    if ones & zeros:
        return None
    while True:
        new_one, new_zero, choice, best = 0, 0, 0, 10**9
        for pos, neg in cnf:
            if pos & ones or neg & zeros:
                continue
            unknown = (pos | neg) & ~(ones | zeros)
            if not unknown:
                return None
            if not unknown & (unknown - 1):
                new_one |= pos & unknown
                new_zero |= neg & unknown
            else:
                size = count_bits(unknown)
                if size < best:
                    choice, best = unknown & -unknown, size
        if new_one & new_zero:
            return None
        if new_one or new_zero:
            ones |= new_one
            zeros |= new_zero
        elif not choice:
            return ones
        else:
            first = solve(cnf, ones | choice, zeros)
            return first if first is not None else solve(cnf, ones, zeros | choice)


def query(pairs, blocks, symmetric=False, ones=0, zeros=0):
    cells = 1
    for k in blocks:
        cells *= k + 1 if symmetric else 1 << k
    cnf = tuple(set(c for pair in pairs for c in clauses(pair, blocks, symmetric)))
    return solve(cnf, ones | (1 << (cells-1)), zeros | 1)


def nonunate(pairs):
    # Coordinate 0 flips output up at context 0011 (bits 3,4 here),
    # down at 0101 (bits 2,4). Remaining coordinates have all four types.
    return query(pairs, (5,), ones=(1 << 25) | (1 << 20), zeros=(1 << 24) | (1 << 21))


def dual(f, n):
    full = (1 << n) - 1
    return sum((1 - bit(f, full ^ i)) << i for i in range(full+1))


if __name__ == "__main__":
    from collections import Counter
    print(generators())
    groups = canonical_classes()
    print('distinct minions', len(groups))
    print(Counter((len(t), nonunate(c[0]) is not None) for t,c in groups.items()))
    for i,(t,c) in enumerate(groups.items()):
        f = nonunate(c[0])
        if f is not None:
            print(i, len(c), c[0], sorted(t), hex(f))
