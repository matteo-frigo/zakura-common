"""Audit the measured payment sizes and evaluate the conditional estimates."""

import csv
import sys
from fractions import Fraction
from math import comb, log2
from pathlib import Path
from statistics import mean, median, quantiles

from polynomial_bench import BATCHES, SAMPLES


def siblings(n, t):
    """Expected number of sibling hashes for t distinct random leaves."""
    assert n > 1 and n & (n - 1) == 0 and 0 < t <= n
    choices = comb(n, t)
    count = Fraction(2 - t)
    for i in range(1, n.bit_length() - 1):
        nodes = 1 << i
        empty = Fraction(comb(n - n // nodes, t), choices)
        count += nodes * (1 - empty)
    return count


def folded_terms(n, k, d, t, cutoff, rank, shorten):
    """Check the two conditional estimates and compute exact sampling error."""
    q = 1 << 256
    b = k + d
    overlap = k + 2 * rank - 2
    assert 5 < rank <= d and b + rank <= cutoff <= n
    assert 0 <= shorten <= overlap < cutoff
    denom = (cutoff - shorten) ** 2 - (n - shorten) * (overlap - shorten)
    assert denom > 0
    count = Fraction(comb(n, shorten), comb(cutoff, shorten))
    count *= (n - shorten) * (cutoff - overlap) // denom
    collision = count**2 * (1 + 2 * overlap) / q**d
    high_rank = Fraction(comb(n, b) * comb(n - b, rank),
                         comb(cutoff, b) * q ** (rank - 5))
    sampling = Fraction(comb(cutoff - 1, t), comb(n, t))
    assert max(high_rank, collision) <= Fraction(1, 1 << 142)
    terms = high_rank, collision, sampling
    bits = [log2(x.denominator) - log2(x.numerator) for x in terms]
    print(f"Folded k={k}: rank {bits[0]:.3f}, collision {bits[1]:.3f}, "
          f"sampling {bits[2]:.3f} bits")
    return sum(terms)


# Data words, circuit bytes, then (n,k,d,t,A,r,s) for each layer.
LAYOUTS = {
    (2, "poly"): (61609, 21680, (131072, 2032, 121, 22, 2255, 69, 2168),
                  (32768, 127, 11, 17, 153, 11, 147)),
    (5, "poly"): (99985, 23508, (262144, 3232, 199, 21, 3649, 110, 3450),
                  (65536, 202, 18, 16, 235, 15, 230)),
    (2, "expanded"): (61609, 21680, (262144, 2032, 136, 19, 2360, 77, 2184),
                      (131072, 127, 13, 14, 171, 12, 149)),
    (5, "expanded"): (99931, 23180, (524288, 3232, 230, 18, 3620, 126, 3482),
                      (262144, 202, 22, 13, 241, 17, 234)),
}


def profile(notes, backend):
    """Return circuit bytes, fixed opening bytes and both query schedules."""
    if backend == "before":
        if notes == 2:
            prefix, views, trees = 21680, 1371, [(2**18, 37), (2**16, 28)]
        else:
            prefix, views, trees = 23508, 1476, [(2**19, 35), (2**17, 27)]
        nonces = 20
    else:
        data, prefix, first, last = LAYOUTS[notes, backend]
        trees = [(layer[0], layer[3]) for layer in (first, last)]
        terminal = (data + 3072 + 511) // 512
        assert terminal == last[1] and 16 * terminal == first[1]
        views = 1 + 2 * (first[2] + last[2] + 18 + terminal + 16 * first[3] + 15 * last[3])
        nonces = 0
    assert views <= 3072
    # Two roots, one mixer seed, field disclosures, grinding nonces and salts.
    fixed = 96 + 16 * views + 8 * nonces + 32 * sum(t for _, t in trees)
    return prefix, fixed, trees


def path_count(sites, leaves, queries):
    """Count missing children directly, independent of Hinoki's Merkle code."""
    nodes = set(map(int, sites.split()))
    assert len(nodes) == len(sites.split()) == queries and 0 <= min(nodes) <= max(nodes) < leaves
    hashes = 0
    while leaves > 1:
        hashes += sum((i ^ 1) not in nodes for i in nodes)
        nodes = {i >> 1 for i in nodes}
        leaves //= 2
    assert nodes == {0}
    return hashes


def measured(samples, notes, backend):
    rows = [r for r in samples if int(r["notes"]) == notes and r["backend"] == backend]
    prefix, fixed, trees = profile(notes, backend)
    for r in rows:
        hashes = 0
        for j, (n, t) in enumerate(trees):
            assert n == int(r[f"leaves{j}"])
            hashes += path_count(r[f"sites{j}"], n, t)
        opening = fixed + 32 * hashes
        assert opening == int(r["opening_bytes"])
        assert prefix + opening == int(r["total_bytes"])
    runs = [r for r in rows if int(r["run"])]
    predicted = fixed + 32 * sum(siblings(n, t) for n, t in trees)
    sizes = [int(r["total_bytes"]) for r in runs]
    print(f"{notes}x{notes} {backend} fixed {fixed}, expected opening {float(predicted):.2f} B, "
          f"expected total {float(predicted + prefix):.2f} B, mean {mean(sizes):.2f} B "
          f"({min(sizes)}..{max(sizes)}), mean opening {mean(sizes)-prefix:.2f} B")
    result = [mean(sizes)]
    for workers in ["1", "8"]:
        group = [r for r in runs if r["workers"] == workers]
        assert len(group) == 24
        print(" ", workers, "worker(s), quartiles in ms")
        for label in ["prove_us", "decode_verify_us"]:
            times = [int(r[label]) / 1000 for r in group]
            print("   ", label, *(round(x, 4) for x in quantiles(times, method="inclusive")))
            result.append(median(times))
    return result


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name(
        "polynomial-payment-samples.csv")
    with source.open() as data:
        samples = list(csv.DictReader(data))
    assert len(samples) == len({r["sha256"] for r in samples}) == 360
    assert {(int(r["workers"]), int(r["batch"]), r["backend"], int(r["notes"]), int(r["run"]))
            for r in samples} == {(w, i, b, n, j) for w in (1, 8)
                                   for i, b in enumerate(BATCHES, 1)
                                   for n in (2, 5) for j in range(SAMPLES + 1)}
    for notes in (2, 5):
        before = measured(samples, notes, "before")
        for backend in ("poly", "expanded"):
            poly = measured(samples, notes, backend)
            print(f"  saved {before[0] - poly[0]:.2f} bytes, % changes in size and medians",
                  *(round(100 * (y / x - 1), 2) for x, y in zip(before, poly)))
            _, _, first, last = LAYOUTS[notes, backend]
            subtotal = folded_terms(*first) + folded_terms(*last) + Fraction(29, 1 << 256)
            assert subtotal <= Fraction(1, 1 << 129)
            print(f"  conditional estimate {-log2(subtotal):.3f} bits")
