"""Finite decision rule and checks for unpinned templates and clause projection.

Input to classify is a list of (strong_mask, weak_mask) ternary relations.
An empty list is allowed. Use padding for shorter predicates.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from census import AT
from ternary import apply_table, bit, generators, members

OPERATIONS = {'AND': (3,0x80), 'OR': (3,0xfe), 'Maj': (3,0xe8),
              'Par': (3,0x96), 'Low': (3,0xea), 'High': (3,0xa8), 'AT': (5,AT)}


@lru_cache(None)
def image(r, n, table):
    return sum(1 << y for y in {apply_table(table, rows)
                               for rows in product(members(r),repeat=n)})


def flip_rows(r):
    return sum(1 << (7^v) for v in members(r))


def unary_maps(pairs):
    # Unary function encoded by the two-bit table f(0) + 2 f(1).
    return {f for f in range(4)
            if all(all(bit(s,sum(bit(f,bit(x,k))<<k for k in range(3))) for x in members(r))
                   for r,s in pairs)}


def classify(pairs):
    maps = unary_maps(pairs)
    if not maps:
        raise ValueError('No homomorphism from the strong to the weak structure.')
    if 0 in maps or 3 in maps:
        return 'Datalog', {}
    successes = {}
    for h in maps:
        oriented = [(r,s if h==2 else flip_rows(s)) for r,s in pairs]
        successes[h] = {name for name,(n,f) in OPERATIONS.items()
                        if all(image(r,n,f)&~s==0 for r,s in oriented)}
    if any(t & {'AND','OR','Maj'} or {'Par','AT'} <= t for t in successes.values()):
        return 'Datalog', successes
    if any(t & {'Low','High','AT'} for t in successes.values()):
        return 'FPC only', successes
    if any('Par' in t for t in successes.values()):
        return 'rank 2 only', successes
    return 'NP-hard', successes


def check():
    # The strong ordered pair is padded to (0,1,0).
    for subset in range(1,16):
        target = sum(1 << (bit(f,0)*5+bit(f,1)*2) for f in range(4) if bit(subset,f))
        assert unary_maps([(1<<2,target)]) == {f for f in range(4) if bit(subset,f)}
        assert classify([(1<<2,target)])[0] == 'Datalog'
    pins = [(1,1),(128,128)]
    neq = (36,36)  # (010) and (101)
    e, nae, positive = 22, 126, 254
    examples = [
        ([], 'Datalog'),
        ([(0,0),(1,1)], 'Datalog'),
        ([(e,nae)], 'FPC only'),
        (pins+[neq,(e,positive)], 'Datalog'),
        ([(105,105),(150,150)], 'rank 2 only'),
        (pins+[neq,(e,positive),(106,positive)], 'NP-hard'),
        (pins+[(104,positive)], 'Datalog'),
    ]
    for pairs,label in examples:
        assert classify(pairs)[0] == label
        assert classify([(r,flip_rows(s)) for r,s in pairs])[0] == label
    changes = Counter()
    for atoms in product(*generators()):
        pairs = [(r, 255 ^ (1 << b)) for r,b in atoms]
        pinned_label, _ = classify(pins + pairs)
        unpinned_label, _ = classify(pairs)
        changes[pinned_label, unpinned_label] += 1
    assert changes == {
        ('NP-hard', 'NP-hard'): 232, ('NP-hard', 'Datalog'): 400,
        ('NP-hard', 'FPC only'): 64, ('FPC only', 'Datalog'): 112,
        ('FPC only', 'FPC only'): 216,
    }
    print('Unpinned four-atom templates: 512 Datalog, 280 FPC outside Datalog, 232 NP-hard.')
    # Weak four-place relation is an actual conjunction of projections. The
    # strong rows have cross-clause correlations; operation preservation still
    # factors clausewise. The clauses forbid different signed patterns.
    def project(x, scope):
        return sum(bit(x,j)<<k for k,j in enumerate(scope))
    clauses = [((0,1,3),2),((1,2,3),5)]
    weak = {x for x in range(16) if all(project(x,j)!=b for j,b in clauses)}
    strong = [x for x in weak if bit(x,0)^bit(x,1)^bit(x,2)^bit(x,3)]
    projected = [(sum(1<<v for v in {project(x,j) for x in strong}),255^(1<<b))
                 for j,b in clauses]
    for table in range(256):
        direct = all(sum(bit(table,sum(bit(x,k)<<i for i,x in enumerate(rr)))<<k
                         for k in range(4)) in weak for rr in product(strong,repeat=3))
        assert direct == all(not image(r,3,table)&~s for r,s in projected)
    print('All 15 nonempty unary-map subsets; logic examples in both labelings; correlated 4-place projection, 256 tables.')


if __name__ == '__main__':
    check()
