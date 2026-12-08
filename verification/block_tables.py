"""Count idempotent two-block tables in K and after each width-three obstruction."""
from itertools import combinations_with_replacement, product

MASKS = (14, 134, 152, 106, 232)
BASE = ((41, 1), (22, 7))


def histograms(mask, size):
    rows = tuple(r for r in range(8) if mask >> r & 1)
    return {tuple(sum((r >> j) & 1 for r in multiset) for j in range(3))
            for multiset in combinations_with_replacement(rows, size)}


def restrictions(atom, k):
    """Each pair of bitmasks describes one forbidden partial table."""
    mask, forbidden = atom
    result = set()
    for a, b in product(histograms(mask, k), histograms(mask, k + 1)):
        cells = [1 << (x + (k + 1) * y) for x, y in zip(a, b)]
        ones = zeros = 0
        for j, cell in enumerate(cells):
            if forbidden >> j & 1:
                ones |= cell
            else:
                zeros |= cell
        if not ones & zeros:
            result.add((ones, zeros))
    return result


def tables(k):
    cells = (k + 1) * (k + 2)
    conditions = set.union(*(restrictions(atom, k) for atom in BASE))
    # Test a restriction as soon as its greatest addressed cell has been assigned.
    by_last = [[] for _ in range(cells)]
    for ones, zeros in conditions:
        by_last[(ones | zeros).bit_length() - 1].append((ones, zeros))
    partial = [0]
    for j, group in enumerate(by_last):
        values = (0,) if j == 0 else (1,) if j == cells - 1 else (0, 1)
        candidates = (t | (v << j) for t in partial for v in values)
        partial = [t for t in candidates
                   if all((~t & ones) or (t & zeros) for ones, zeros in group)]
    return partial


def main():
    expected = ((3, 2, 2, 2, 3, 3), (4, 1, 1, 1, 2, 3), (3, 0, 0, 0, 0, 0))
    pinned_232 = {}
    print("blocks  K  14  134  152  106  232")
    for k, want in enumerate(expected, 1):
        base = tables(k)
        counts = [len(base)]
        for mask in MASKS:
            conditions = restrictions((mask, 0), k)
            counts.append(sum(all((~t & ones) or (t & zeros)
                                  for ones, zeros in conditions) for t in base))
        assert tuple(counts) == want, counts
        print(f"({k},{k+1})", *counts)
        pinned_232[k] = counts[1 + MASKS.index(232)]
        if k == 3:
            assert sorted(base) == [0x88CEE, 0x8CCEE, 0xF7310]

    assert (pinned_232[2], pinned_232[3]) == (3, 0)
    print("Pinned K + (232,0): three (2,3) tables and no (3,4) table.")


if __name__ == "__main__":
    main()
