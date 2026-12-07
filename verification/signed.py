"""All +/- unit-weight threshold operations through arity seven, up to input permutation."""
from functools import lru_cache
from geometry import sumset
from ternary import bit, canonical_classes, members


@lru_cache(None)
def sums(r,p,q):
    return {tuple(x[j]-y[j] for j in range(3))
            for x in sumset(r,p) for y in sumset(r,q)}


@lru_cache(None)
def permits(r,b,p,q,c):
    return all(any((v[j]>c)!=bool(bit(b,j)) for j in range(3)) for v in sums(r,p,q))


def direct(r,p,q):
    """Independent set recursion, subtracting one row at a time."""
    values = {(0,0,0)}
    for sign in [1]*p+[-1]*q:
        values = {tuple(v[j]+sign*bit(x,j) for j in range(3))
                  for v in values for x in members(r)}
    return values


def check():
    classes = canonical_classes()
    for i,family in enumerate(classes.values()):
        rep = family[0]
        counts = []
        for n in range(3,8):
            accepted = 0
            for q in range(n+1):
                p = n-q
                for r,_ in rep:
                    assert sums(r,p,q) == direct(r,p,q)
                # The endpoints force 0 <= c < p-q in an idempotent orientation.
                for c in range(max(0,p-q)):
                    accepted += all(permits(r,b,p,q,c) for r,b in rep)
            counts.append(accepted)
        print('class',i,'accepted (p,q,integer cutoff) by arity 3..7:',counts)


if __name__ == '__main__':
    check()
