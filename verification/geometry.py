"""Exact thresholds, sign obstructions, local rounding, and algebraic identities."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from ternary import (CUBE, PERMS, allowed, apply_table, bit, canonical, canonical_classes,
                     count_bits, dual, generators, members, permute)
from census import AT, HIGH, LOW


@lru_cache(None)
def sumset(r, k):
    if k == 0:
        return {(0,0,0)}
    return {tuple(t[j]+bit(x,j) for j in range(3))
            for t in sumset(r,k-1) for x in members(r)}


def signed_image(r, positive, negative, cutoff):
    return {sum(int(a[j]-b[j]>cutoff)<<j for j in range(3))
            for a in sumset(r,positive) for b in sumset(r,negative)}


def supports(r):
    return next(((w, c) for w in product(range(4),repeat=3)
                 for vals in [{sum(w[i]*bit(x,i) for i in range(3)) for x in members(r)}]
                 if len(vals)==1 for c in vals if c>0), None)


def threshold_minors(t):
    """Enumerate all tie-free three-weight majority comparisons in the simplex."""
    cuts = sorted({Fraction(0), t, 1-t, Fraction(1)})
    result = set()
    for bounds in product(zip(cuts,cuts[1:]),repeat=3):
        lo, hi = zip(*bounds)
        if not sum(lo) < 1 < sum(hi):
            continue
        scale = (1 - sum(lo))/(sum(hi)-sum(lo))
        w = [a+(b-a)*scale for a,b in bounds]
        assert sum(w)==1
        result.add(sum((sum(w[j]*bit(x,j) for j in range(3))>t)<<x for x in CUBE))
    return result


def check():
    bad = set()
    weights = {}
    for r in range(2,256,2):
        witness = 0 in signed_image(r,3,2,0)
        supp = supports(r)
        assert witness == (supp is None)
        if witness:
            bad.add(r)
        else:
            weights[r] = supp
    minimal = {r for r in bad if all((r^(1<<x)) not in bad for x in members(r))}
    reps = sorted({canonical(members(r),0)[0] for r in minimal})
    assert (len(bad),len(minimal),reps) == (67,13,[14,106,134,152,232])
    print('AT5 masks: 128 including empty, 67 fail, 13 minimal, representatives',reps)
    print('positive weights for nonempty good masks',len(weights),'example',weights[22])
    assert 0 in signed_image(14,2,1,0)
    all_orbits = []
    for t in (Fraction(1,4),Fraction(1,3),Fraction(2,5),Fraction(1,2),
              Fraction(3,5),Fraction(2,3),Fraction(3,4)):
        ops = threshold_minors(t)
        all_orbits.append(ops)
        print('threshold',str(t),'ternary minors',','.join(format(x,'02x') for x in sorted(ops)))
    assert all_orbits[1] == {0xaa,0xcc,0xf0,0xee,0xfa,0xfc} | LOW
    assert all_orbits[5] == {dual(f,3) for f in all_orbits[1]}
    # Exhaust all choices of a bad affine-compatible AT pattern and the
    # other three obstructions. The only possible nonprojection is XOR3.
    parity = 0x96
    affine_bad = set()
    for r in minimal:
        if all((x^y^z)!=0 for x,y,z in product(members(r),repeat=3)):
            for b in CUBE:
                affine_bad.add(canonical([x^b for x in members(r)],b))
    assert {canonical(members(r),0)[0] for r in minimal
            if 0 not in {a^b^c for a,b,c in product(members(r),repeat=3)}}=={134}
    verified = 0
    for pairs in product(*generators()[:3],sorted(affine_bad)):
        ts = frozenset.intersection(*(allowed(p) for p in pairs))
        if parity in ts:
            assert ts == {0xaa,0xcc,0xf0,parity}
            verified += 1
    print('parity residual, aligned obstruction choices',verified)
    # Directly exercise the parity-plus-AT rounding lemma. Frozen positions
    # agree with the forbidden output (normalized to zero). All other
    # positions must actually be free in the remaining local table.
    tested = 0
    for r in weights:
        rows = members(r)
        if any(a^b^c==0 for a,b,c in product(rows,repeat=3)):
            continue
        for frozen in CUBE:
            live = 7 ^ frozen
            sub = [v for v in rows if v&frozen==0]
            if not sub or any(len({bit(v,i) for v in sub})!=2 for i in range(3) if bit(live,i)):
                continue
            constraints = [s for s in range(8) if s&~live==0 and count_bits(s)<=2]
            assert any(all(v&s != s for v in sub) for s in constraints)
            tested += 1
    print('parity plus AT local rounding cases',tested)


if __name__ == '__main__':
    check()
