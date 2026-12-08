"""Eight-input weighted threshold on the pinned K + (232, 0) template."""
from itertools import product

from block_tables import BASE
from semantic_images import output
from templates import classify
from ternary import apply_table, count_bits, members

ATOMS = BASE + ((232, 0),)


def main():
    pins = [(1, 1), (128, 128)]
    assert classify(pins + [(r, 255 ^ (1 << b)) for r, b in ATOMS]) == ("NP-hard", {2: set()})
    for (r, b), tests in zip(ATOMS, ((0, 2, 4, 5), (1, 3), (6,))):
        for test in tests:
            assert any(output(rows, test) == b for rows in
                       product(members(r), repeat=5 if test == 6 else 3))

    values = [count_bits(x & 31) > count_bits(x >> 5) for x in range(256)]
    table = sum(v << x for x, v in enumerate(values))
    assert not values[0] and values[255]
    matrix_count = 0
    for r, b in ATOMS:
        matrix_count += len(members(r)) ** 8
        assert all(apply_table(table, rows) != b for rows in product(members(r), repeat=8))

    # Group all completions by their restriction to a proposed support.
    supports = [set(), set()]
    for mask in range(256):
        outputs = {}
        for x, v in enumerate(values):
            restriction = x & mask
            outputs[restriction] = outputs.get(restriction, 0) | (1 << v)
        for v in (0, 1):
            if (1 << v) in outputs.values():
                supports[v].add(mask)
    sizes = [min(map(count_bits, family)) for family in supports]
    shared = min(count_bits(a | b) for a, b in product(*supports))
    assert sizes == [5, 4] and shared == 5
    print(f"Pinned eight-input witness: all seven tests fail; all {matrix_count:,} matrices pass.")
    print("Minimum zero, one and shared certificate support sizes:", *sizes, shared)


if __name__ == "__main__":
    main()
