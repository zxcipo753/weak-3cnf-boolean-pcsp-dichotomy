"""Check every packed Lean image byte by direct Boolean matrix evaluation."""
from itertools import product
from pathlib import Path
import re

from templates import classify, unary_maps


def output(rows, index):
    x, y, z = rows[:3]
    if index == 0:
        return x & y & z
    if index == 1:
        return x | y | z
    if index == 2:
        return (x & y) | (x & z) | (y & z)
    if index == 3:
        return x ^ y ^ z
    if index == 4:
        return x | (y & z)
    if index == 5:
        return x & (y | z)
    a, b = rows[3:]
    return sum((sum((v >> j) & 1 for v in (x, y, z)) >
                sum((v >> j) & 1 for v in (a, b))) << j for j in range(3))


def direct_images(index):
    """A matrix is admissible exactly when each of its rows is in the strong relation."""
    matrices = [(sum(1 << v for v in set(rows)), 1 << output(rows, index))
                for rows in product(range(8), repeat=5 if index == 6 else 3)]
    images = []
    for strong in range(256):
        image = 0
        for required, result in matrices:
            if required & ~strong == 0:
                image |= result
        images.append(image)
    return images


def main():
    source = Path(__file__).resolve().parents[1] / "lean/Paper1Lean/ImageTables.lean"
    block = source.read_text().split("def checkedTables : List Nat := [")[1].split("]")[0]
    packed = [int(s, 16) for s in re.findall(r"0x[0-9a-f]+", block)]
    assert len(packed) == 7
    images = [direct_images(i) for i in range(7)]
    for table, image in zip(packed, images):
        assert image == [(table >> (8 * r)) & 255 for r in range(256)]

    counts = [[0, 0] for _ in range(3)]  # hard, positive
    for weak in range(256):
        swapped = sum(1 << (7 - x) for x in range(8) if weak >> x & 1)
        for strong in range(256):
            identity = strong & ~weak == 0
            negation = strong & ~swapped == 0
            constant = strong == 0 or bool(weak & 129)
            pinned = any(image[strong] & ~weak == 0 for image in images)
            positive = constant or pinned or any(image[strong] & ~swapped == 0 for image in images)
            if identity:
                counts[0][positive] += 1
                counts[1][pinned] += 1
            if identity or negation or constant:
                counts[2][positive] += 1
    assert counts == [[51, 6510], [192, 6369], [89, 50178]], counts
    atoms = [(6, 0), (22, 7), (22, 0), (7, 3)]
    pairs = [(r, 255 ^ (1 << b)) for r, b in atoms]
    assert classify([(1, 1), (128, 128)] + pairs)[0] == "NP-hard"
    assert classify(pairs) == ("FPC only", {1: {"Low", "AT"}, 2: set()})
    assert unary_maps([(126, 126)]) == {1, 2}
    assert classify([(126, 126)])[0] == "NP-hard"
    assert classify([(150, 254), (36, 36)])[0] == "rank 2 only"
    print("All 1,792 image bytes agree with direct matrix evaluation.")
    print("Single relation (hard, positive):", counts)
    print("Both orientation examples and the strictly weakened parity example passed.")


if __name__ == "__main__":
    main()
