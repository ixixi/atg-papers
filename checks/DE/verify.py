"""Check the seven tables of the four-digit preprint using only Python 3.10+.

Run python3 checks/DE/verify.py [path/to/certificates.json].
Move rows are [stage, line, inputs, outputs, multiplicity]. For two and
three copies these are literal rows. The other schedules use one row per
orbit, as printed. The weight arrays concatenate horizons 2, 3 and 4.
All arithmetic below is integral. The checks address the finite data.
The general implications for tensor maps are proved in the paper and Lean.
"""

from collections import Counter
from itertools import permutations, product
import json
from pathlib import Path
import sys


ALPHABET = "012345"
P, Q, S = "0124", "0135", "0123"


def words(n, letters=ALPHABET):
    return map("".join, product(letters, repeat=n))


def block(n, letters, copies):
    return Counter({w: copies for w in words(n, letters)})


GRID = list(words(4))
LINES = sorted({w[:j] + "*" + w[j + 1:] for j in range(4) for w in GRID})


def natural(x):
    return type(x) is int and x >= 0


def images(line, left, right, mode):
    """Deduplicate images within one row, including permutations of a set."""
    assert line in LINES
    for side in (left, right):
        assert isinstance(side, str) and set(side) <= set(ALPHABET)
        assert len(set(side)) == len(side)
    assert len(left) == len(right) + 1 and set(left).isdisjoint(right)
    pair = tuple(tuple(line.replace("*", a) for a in side) for side in (left, right))
    if mode == "literal":
        return {pair}
    orders = list(permutations(range(4)))
    if mode == "cyclic":
        orders = [tuple((j + k) % 4 for j in range(4)) for k in range(4)]
    result = set()
    for flips in product(range(2), repeat=4):
        if mode == "cyclic" and sum(flips) % 2:
            continue
        for exchange in (0, 1):
            def change(w):
                return "".join(str(int(a) ^ (bit if a in "01" else exchange))
                               for bit, a in zip(flips, w))

            swapped = [[change(w) for w in side] for side in pair]
            for order in orders:
                result.add(tuple(tuple(sorted("".join(w[j] for j in order) for w in side))
                                 for side in swapped))
    return result


def replay(rows, mode, q, p, volumes):
    stock = block(4, P, q) + block(4, Q, q)
    target = block(4, S, p)
    uses = [Counter() for _ in volumes]
    outputs = [Counter() for _ in volumes]
    for stage, line, left, right, count in rows:
        assert natural(stage) and 1 <= stage <= len(volumes)
        assert natural(count) and count > 0
        for incoming, outgoing in images(line, left, right, mode):
            for w in incoming:
                uses[stage - 1][w] += count
            for w in outgoing:
                outputs[stage - 1][w] += count
    for j, (take, give, size) in enumerate(zip(uses, outputs, volumes), 1):
        assert take <= stock, (j, "unavailable inputs", take - stock)
        stock.subtract(take)
        stock.update(give)
        assert stock.total() == size, (j, stock.total(), size)
    assert target <= stock, ("unmet demand", target - stock)
    print(f"{q} to {p} copies in {len(volumes)} stages, surplus {stock.total() - target.total()}")


def small(data, q, active, counts):
    assert set(data) == {"loss", "moves"}
    assert len(data["loss"]) == 6
    losses = {}
    for a, (moving, last) in enumerate(data["loss"]):
        for column in (moving, last):
            assert isinstance(column, str) and len(column) == 36 and set(column) <= set("01234")
        for j, bc in enumerate(words(2)):
            abc = str(a) + bc
            for i in range(3):
                pattern = "*" + abc
                losses[pattern[i:3] + pattern[:i] + pattern[3]] = int(moving[j])
            losses[abc + "*"] = int(last[j])
    assert sorted(losses) == LINES and sum(losses.values()) == 256 * q
    assert sum(x > 0 for x in losses.values()) == active

    rows = data["moves"]
    sizes = [512 * q - sum(counts[:j + 1]) for j in range(len(counts))]
    replay(rows, "literal", q, q, sizes)
    signed = {line: Counter() for line in LINES}
    for _, line, left, right, n in rows:
        assert n == 1
        signed[line].update(left)
        signed[line].subtract(right)
    # Reconstruct a saturated flow directly from the moves.
    demand = block(4, P, q) + block(4, Q, q)
    demand.subtract(block(4, S, q))
    incoming = Counter()
    for line, loss in losses.items():
        row = 0
        for a in ALPHABET:
            x = line.replace("*", a)
            flow = loss + signed[line][a]
            assert 0 <= flow <= 2 * loss
            row += flow
            demand[x] += loss
            incoming[x] += flow
        assert row == 7 * loss, line
    assert incoming == demand and incoming.total() == 7 * 256 * q
    print(f"{active} active lines, {incoming.total()} units of flow")


def triples(cells):
    assert len(cells) == 2
    stages = [block(3, P, 1) + block(3, Q, 1)]
    for table in cells:
        assert len(table) == 6 and all(len(row) == 6 for row in table)
        stock = Counter()
        for b, row in enumerate(table):
            for c, cell in enumerate(row):
                assert isinstance(cell, str) and len(cell) == 4 and set(cell) <= set("012")
                for a, n in enumerate(cell):
                    stock[f"{a}{b}{c}"] = int(n)
        stages.append(stock)
    stages.append(block(3, S, 1))
    assert [stock.total() for stock in stages] == [128, 100, 80, 64]
    for j, expected in enumerate((28, 20, 16)):
        changed = 0
        for pair in words(2):
            line = [pair[:j] + a + pair[j:] for a in ALPHABET]
            delta = [stages[j][w] - stages[j + 1][w] for w in line]
            if any(delta):
                assert sum(delta) == 1 and max(map(abs, delta)) <= 1
                changed += 1
        assert changed == expected
    print("Three digits, 64 output words")


def kind(w):
    return min("".join(sorted(w)), "".join(sorted(w.translate(str.maketrans("abuv", "bavu")))))


def weights(stationary, timed):
    types = {w: kind("".join("ccabuv"[int(a)] for a in w)) for w in GRID}
    assert all(len(k) == 4 and set(k) <= set("cabuv") for k in [*stationary, *timed])
    assert all(natural(x) for x in stationary.values())
    assert all(isinstance(v, list) and len(v) == 12 and all(map(natural, v)) for v in timed.values())
    a = {kind(k): v for k, v in stationary.items()}
    b = {kind(k): v for k, v in timed.items()}
    assert set(a) == set(b) == set(types.values()) and len(stationary) == len(timed) == len(a) == 38

    def total(wt, letters):
        return sum(wt[w] for w in words(4, letters))

    fixed = {w: a[k] for w, k in types.items()}
    assert [total(fixed, x) for x in (P, Q, S)] == [5047, 5047, 10010]
    for line in LINES:
        values = [fixed[line.replace("*", x)] for x in ALPHABET]
        assert sum(abs(x - values[0]) for x in values) <= values[0]
    for start, h, first, last in [(0, 2, 1820, 1872), (3, 3, 2890, 2886), (7, 4, 4182, 4154)]:
        path = [{w: b[k][j] for w, k in types.items()} for j in range(start, start + h + 1)]
        assert total(path[0], P) + total(path[0], Q) == first
        assert total(path[-1], S) == last
        for u, v in zip(path, path[1:]):
            assert all(u[w] >= v[w] for w in GRID)
            for line in LINES:
                xs = [line.replace("*", x) for x in ALPHABET]
                endpoints = sorted(x for w in xs for x in (u[w], v[w]))
                assert sum(endpoints[:7]) >= sum(v[w] for w in xs)
                assert any(sum(abs(min(u[w], max(v[w], z)) - z) for w in xs) <= z
                           for z in range(22))
    print("Stationary and timed weight tests passed on all 864 lines")


def unique(pairs):
    result = dict(pairs)
    assert len(result) == len(pairs), "duplicate key"
    return result


def verify(data):
    assert set(data) == {"copies2", "copies3", "copies8", "gain", "depth2", "depth3", "depth4",
                         "threeDigits", "stationary", "timed"}
    small(data["copies2"], 2, 432, [239, 112, 79, 46, 20, 14, 2])
    small(data["copies3"], 3, 532, [395, 189, 137, 33, 14])
    triples(data["threeDigits"])
    weights(data["stationary"], data["timed"])
    replay(data["copies8"], "cyclic", 8, 8, [3408, 3040, 2544, 2048])
    replay(data["gain"], "full", 34320, 34608, [16327776, 14436480, 12722016, 10745472, 8859648])
    replay(data["depth2"], "full", 3456, 3360, [1323232, 927264])
    replay(data["depth3"], "full", 831168, 832320, [331742400, 271834752, 213905088])
    replay(data["depth4"], "full", 1196352, 1204416, [539779200, 493279776, 389966976, 308330496])


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O or PYTHONOPTIMIZE to enable certificate checks.")
    if len(sys.argv) > 2:
        sys.exit("Usage: python3 verify.py [certificates.json]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("certificates.json")
    verify(json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique))
    print("All seven tables verified.")
