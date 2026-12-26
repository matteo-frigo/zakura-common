"""Reproduce the payment measurements and the two alternative size models.

Run with Python 3.9 or later. Only the folded and BEEP columns use Rust proofs.
See polynomial-benchmarks.md for assumptions and source revisions.
"""

import csv
from fractions import Fraction
from math import comb, isqrt, log2
from pathlib import Path
from statistics import mean, median
from typing import NamedTuple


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
    """Evaluate the proposed bounds (2), (5), (6), (7) from the shared chat."""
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
    assert sampling <= Fraction(1, 1 << 130) < Fraction(comb(cutoff, t), comb(n, t))
    terms = high_rank, collision, sampling
    bits = [log2(x.denominator) - log2(x.numerator) for x in terms]
    print(f"Folded k={k}: rank {bits[0]:.3f}, collision {bits[1]:.3f}, "
          f"sampling {bits[2]:.3f} bits")
    return sum(terms)


def measured(samples, notes, prefix, batch, fixed, trees):
    rows = [r for r in samples if int(r["notes"]) == notes and r["batch"].startswith(batch)]
    assert len(rows) == 22
    for r in rows:
        size = int(r["total_bytes"]) - prefix
        assert size == int(r["opening_bytes"]) == fixed + 32 * int(r["sibling_hashes"])
    runs = [r for r in rows if int(r["run"]) > 0]
    assert len(runs) == 20
    predicted = fixed + 32 * sum(siblings(1 << log_n, t) for log_n, t in trees)
    sizes = [int(r["total_bytes"]) for r in runs]
    prove = median(int(r["prove_us"]) for r in runs) / 1000
    verify = median(int(r["decode_verify_us"]) for r in runs) / 1000
    print(f"{notes}x{notes} {batch}: expected opening {float(predicted):.2f} B, "
          f"expected total {float(predicted + prefix):.2f} B, mean {mean(sizes):.1f} B "
          f"({min(sizes)}..{max(sizes)}), median times {prove:.4f}/{verify:.4f} ms")


class Layer(NamedTuple):
    rows: int  # includes three extra masks at the root
    k: int
    n: int
    s: int
    t: int

    def error(self):
        """Recursive Polygero, 'Admissible parameters', interactive oracle only."""
        _, k, n, s, t = self
        q = 1 << 256
        c = k + 2 * s + 1
        h = max(c, 2 * k + s)
        assert 1 <= t <= n and 1 <= k and s >= 0 and h <= n and n + k <= q
        mu = Fraction(comb(n, c), q ** (s + 1))
        assert mu + Fraction(1, q) < 1
        delta = Fraction(comb(h - 1, t), comb(n, t))
        omega = Fraction(comb(k + 2 * s - 1, t), comb(n, t))
        threshold = q * (q - 1) * omega
        u = max(1, isqrt(threshold.numerator // threshold.denominator))
        if u * (u + 1) < threshold:
            u += 1
        assert (u == 1 or (u - 1) * u < threshold) and threshold <= u * (u + 1)
        theta = max(delta, Fraction(u - 1, 2 * (q - 1)) + Fraction(q, 2 * u) * omega)
        return theta + (1 - theta) * (mu + Fraction(1, q))


def straight(notes, prefix, words, root_log, *layers):
    # Paired Hinoki words, one extra trace coordinate, no mixer or fold pins.
    payload = words // 2
    opening = 16
    success = 1
    for depth, layer in enumerate(layers):
        rows, k, n, s, t = layer
        root = depth == 0
        assert (rows - 3 * root) * (k - t * root) >= payload
        assert rows * n <= 16 << (root_log - 2 * depth)
        error = layer.error()
        assert error < Fraction(1, 1 << 130)
        success *= 1 - error
        # One root per layer, all row entries, root salts, shared siblings.
        opening += 32 * (1 + (rows + root) * t + siblings(n, t))
        payload = 3 * k + s
    opening += 32 * payload
    print(f"{notes}x{notes} straight (depth {len(layers)}): "
          f"opening {float(opening):.2f} B, total {float(prefix + opening):.2f} B, "
          f"oracle bound {-log2(1 - success):.2f} bits")


if __name__ == "__main__":
    with Path(__file__).with_name("polynomial-payment-samples.csv").open() as data:
        samples = list(csv.DictReader(data))
    measured(samples, 2, 21680, "before", 24480, [(18, 37), (17, 28)])
    measured(samples, 2, 21680, "poly", 29808, [(17, 23), (15, 17)])
    measured(samples, 5, 23508, "before", 28624, [(19, 35), (18, 27)])
    measured(samples, 5, 23508, "poly", 33712, [(18, 21), (16, 16)])
    for notes, first, second in [
        (2, (131072, 2016, 110, 23, 2618, 63, 2139), (32768, 126, 11, 17, 172, 11, 146)),
        (5, (262144, 3216, 200, 21, 3600, 110, 3434), (65536, 201, 18, 16, 243, 15, 229)),
    ]:
        subtotal = folded_terms(*first) + folded_terms(*second)
        print(f"{notes}x{notes} folded subtotal {-log2(subtotal):.3f} bits")
    straight(2, 21680, 62280, 17, Layer(56, 634, 32768, 18, 46))
    straight(2, 21680, 62280, 17, Layer(29, 1244, 65536, 36, 46),
             Layer(16, 236, 32768, 8, 37))
    straight(5, 23508, 100656, 18, Layer(63, 882, 65536, 28, 43))
    straight(5, 23508, 100656, 18, Layer(31, 1841, 131072, 57, 43),
             Layer(26, 215, 32768, 8, 36))
