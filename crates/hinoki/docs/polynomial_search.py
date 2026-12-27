"""Local size search for the supported two-layer schedules.

For each table geometry, vary both query counts and share the sampling
budget. Estimate candidate degrees with logarithms, then check the chosen
schedules with exact arithmetic. This is a tuning heuristic.
"""

from functools import lru_cache
from fractions import Fraction
from math import ceil, comb, lgamma, log, log2

from polynomial_sizes import LAYOUTS, folded_terms, siblings


@lru_cache(maxsize=8192)
def log_choose(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def parameters(n, k, a):
    """Increase degree and rank until both estimates fit in 2^-142."""
    d = 6
    while True:
        b = k + d
        r = 6
        while b + r <= a:
            bits = (256 * (r - 5) + log_choose(a, b) - log_choose(n, b)
                    - log_choose(n - b, r))
            if bits >= 142:
                break
            r += ceil((142 - bits) / 256)
        if b + r > a:
            return None
        overlap = k + 2 * r - 2
        if overlap >= a:
            return None
        # First shortening with a strictly positive denominator.
        s = max(0, (n * overlap - a * a) // (n + overlap - 2 * a) + 1)
        gap = (a - s)**2 - (n - s) * (overlap - s)
        count = (n - s) * (a - overlap) // gap
        log_list = log_choose(n, s) - log_choose(a, s) + log2(count)
        bits = 256 * d - 2 * log_list - log2(1 + 2 * overlap)
        if bits >= 142 and d >= r:
            return d, r, s
        d = max(r, d + ceil((142 - bits) / 256))


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def irreducible(f):
    """Check gcd(f, X^(2^i) + X) for all possible small factor degrees."""
    x = 2
    for _ in range((f.bit_length() - 1) // 2):
        x = remainder(int("0".join(bin(x)[2:]), 2), f)
        a, b = f, x ^ 2
        while b:
            a, b = b, remainder(a, b)
        if a != 1:
            return False
    return True


@lru_cache(maxsize=None)
def auxiliary(d):
    m = d // (d & -d)
    for i in range(2, m - 1):
        if irreducible((1 << m) | (1 << (m - 1)) | (1 << i) | 3):
            return m, i
    return None


def choices(layer, terminal):
    """Search near the query count with fewer than two extra rows of overhead."""
    n, k, degree, queries, *_ = layer
    candidates = {}
    rows = 16 if terminal else 17  # one salt, one omitted terminal lane
    cap = degree + rows * (queries + 2) + siblings(n, queries)
    for t in range(queries - 3, queries + 4):
        base = rows * t + siblings(n, t)
        denom = comb(n, t)
        a = ceil(n * 2**(-129 / t)) + t
        for a in range(a, k, -1):
            units = (comb(a - 1, t) * 2**140 + denom - 1) // denom
            if units > 2046:
                continue
            params = parameters(n, k, a)
            if not params:
                break
            d, rank, s = params
            if base + d > cap:
                break
            # Retain the lowest sampling cost for this message length.
            candidates[base + d] = (units, (n, k, d, t, a, rank, s))
            if units == 1:
                break
    return sorted((cost, units, p) for cost, (units, p) in candidates.items())


def tune(first, last):
    pairs = sorted((x + y, u + v, a, b)
                   for x, u, a in choices(first, False)
                   for y, v, b in choices(last, True) if u + v <= 2046)
    for _, units, a, b in pairs:
        if auxiliary(a[2]) and auxiliary(b[2]):
            return units, a, b
    raise ValueError("no supported degree pair in this search window")


if __name__ == "__main__":
    for name, (_, _, first, last) in LAYOUTS.items():
        units, a, b = tune(first, last)
        print(name, "sampling budget", units, "/ 2046")
        print(a, auxiliary(a[2]), b, auxiliary(b[2]))
        assert (a, b) == (first, last)
        assert folded_terms(*a) + folded_terms(*b) + Fraction(29, 1 << 256) <= Fraction(1, 1 << 129)
