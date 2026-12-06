"""Finite checks of the two-layer construction and its decoded fibres."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product


def closed(family):
    return all(a | b in family for a, b in combinations_with_replacement(family, 2))


def pack(rows, width):
    return sum(row << (width * i) for i, row in enumerate(rows))


def masks(rows, width, copies):
    return {pack(t, width) for t in product(rows, repeat=copies)}


def freq(rows, bit):
    return Fraction(sum(bool(row & (1 << bit)) for row in rows), len(rows))


def verify_sparse_or(template, s):
    width = max(template).bit_length()
    original_data = masks(template, width, s)
    top = max(original_data)
    data_width = s * width
    star = 1 << data_width
    data_or_star = original_data | {top | star}
    m = len(original_data)
    t = 1
    while (m + 1)**t < 2 * m**t:
        t += 1
    whole = masks(data_or_star, data_width + 1, t)
    low = masks(original_data, data_width + 1, t)
    all_marked = whole - low
    # Reverse integer value within equal cardinality is an arbitrary tie breaker.
    ordered = sorted(all_marked, key=lambda row: (row.bit_count(), row), reverse=True)
    high = set(ordered[:len(low)])
    assert len(high) == len(low) == m**t
    assert high.isdisjoint(low) and closed(low) and closed(high)
    assert all(a | b in high for a in high for b in whole)
    assert len(low) <= len(all_marked) < (1 + Fraction(2, m)) * len(low)
    for bit in range(t * (data_width + 1)):
        within = bit % (data_width + 1)
        p = 0 if within == data_width else freq(original_data, within)
        assert freq(low, bit) == p
        assert freq(all_marked, bit) <= p + Fraction(2, m + 1)
        assert freq(high, bit) < p + Fraction(2, m)
    # Check the actual decoded full extension; the first two bits are local.
    star_mask = pack([star] * t, data_width + 1)
    original = {1, 2, 3, 5, 7}
    lifted = {(row << 2) | (a & 3) for a in original for row in (high if a & 4 else low)}
    assert closed(lifted)
    decode = lambda x: (x & 3) | (4 if (x >> 2) & star_mask else 0)
    assert Counter(map(decode, lifted)) == {a: m**t for a in original}
    assert all(decode(a | b) == decode(a) | decode(b) for a, b in combinations_with_replacement(lifted, 2))
    assert lifted & set(range(4)) == original & set(range(4))
    print(f"sparse OR H={sorted(template)}, s={s}, t={t}, W={len(all_marked)}, "
          f"each layer={len(low)}, lifted N={len(lifted)}")


if __name__ == "__main__":
    for rows, power in [({0, 1}, 1), ({0, 1, 3}, 1), ({0, 1}, 2), ({0, 1, 2, 3}, 1)]:
        verify_sparse_or(rows, power)
