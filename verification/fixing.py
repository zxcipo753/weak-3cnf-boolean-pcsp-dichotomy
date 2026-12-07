"""Exact certificate stress tests in the maximal unfolded residual minion."""
from functools import lru_cache
from ternary import clauses, count_bits, nonunate, solve

BASE = ((41, 1), (22, 7))  # disjoint losing unions, and no all-winning tripartition
NAND = (106, 0)  # {001,011,101,110}
POSITIVE_ROWS = (14, 134, 152, 106, 232)


@lru_cache(None)
def cnf(n, target):
    return tuple(set(c for pair in BASE + ((target, 0),)
                     for c in clauses(pair, (n,), False)))


def certificate_test(n, p, target, bound, value, extra=()):
    """p positive singleton coordinates, the others nonincreasing.
    Failure of all favorable certificates of size <=bound gives unit literals
    at the least favorable completion. Unateness is proved from BASE.
    """
    full = (1 << n) - 1
    pos = (1 << p) - 1
    neg = full ^ pos
    ones = (1 << full) | sum(1 << (1 << i) for i in range(p))
    zeros = 1 | sum(1 << (1 << i) for i in range(p, n))
    for assignment in range(full + 1):
        if count_bits(assignment ^ (neg if value else pos)) <= bound:
            if value:
                zeros |= 1 << assignment
            else:
                ones |= 1 << assignment
    if ones & zeros:
        return None
    return solve(cnf(n,target) + extra, ones, zeros)


if __name__ == '__main__':
    for m in POSITIVE_ROWS:
        print('normalized mask', m, flush=True)
        for n in range(3,8):
            certs = [next(b for b in range(1,n+1)
                          if not any(certificate_test(n,p,m,b,value) is not None
                                     for p in range(1,n+1))) for value in (0,1)]
            print(n, certs, flush=True)
