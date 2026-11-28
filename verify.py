"""Exact checks of the manuscript, using set partitions and polynomial determinants."""

import json
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb


@cache
def partitions(N, k, r):
    if k == 0:
        return int(N == 0)
    if N < r * k:
        return 0
    if k == 1:
        return 1
    # Choose the entire block containing label 1, not the two-block formula.
    return sum(
        comb(N - 1, b - 1) * partitions(N - b, k - 1, r)
        for b in range(r, N - r * (k - 1) + 1)
    )


@cache
def row(r, n):
    return tuple(partitions(n + (r - 1) * k, k, r) for k in range(n + 1))


def det_poly(r, I, J, cap):
    """Leibniz determinant modulo x^(cap+1), sharing column subsets."""
    states = {0: [1] + [0] * cap}
    for i in I:
        new = {}
        for mask, poly in states.items():
            for j, col in enumerate(J):
                bit = 1 << j
                if mask & bit:
                    continue
                sign = (-1) ** ((mask >> (j + 1)).bit_count() % 2)
                out = new.setdefault(mask | bit, [0] * (cap + 1))
                entry = row(r, i + col)
                for k, a in enumerate(poly):
                    if a:
                        for t, b in enumerate(entry[:cap - k + 1]):
                            out[k + t] += sign * a * b
        states = new
    return states[(1 << len(I)) - 1]


def det_int(matrix):
    a = [line[:] for line in matrix]
    n = len(a)
    previous, sign = 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            pivot = next((j for j in range(k + 1, n) if a[j][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(value, previous)
                require(rem == 0, "inexact Bareiss division")
        previous = a[k][k]
    return sign * a[-1][-1]


def alternant(nodes):
    return det_int([
        [comb(i, k) for k in range(len(nodes) - 1)] + [2**i]
        for i in nodes
    ])


def scaled_matrix(r, I, J, Q):
    # Row/column factors Q^i and Q^j clear all denominators at x=1/Q.
    def entry(n):
        v = 0
        for coefficient in row(r, n):
            v = v * Q + coefficient
        return v

    return [[entry(i + j) for j in J] for i in I]


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def check_small_minors():
    counts = {}
    for r in range(1, 13):
        for k in (2, 3):
            for I, J in product(combinations(range(6), k), repeat=2):
                cap = 2 * k - 1
                p = det_poly(r, I, J, cap)
                corner = I[0] == J[0] == 0
                if r < 3 and k == 3 and not corner:
                    require(not any(p), (r, I, J, p))
                    name = "control_r1_r2_vanish_through_degree_5"
                else:
                    degree = (2 * k - 3) if corner else cap
                    sign = -1 if k == 3 and not corner else 1
                    require(not any(p[:degree]) and sign * p[degree] > 0,
                            (r, I, J, p))
                    family = "r3_to_12" if r >= 3 else "control_r1_r2"
                    name = f"{family}_order_{k}_{'corner' if corner else 'away'}"
                counts[name] = counts.get(name, 0) + 1
    return counts


def check_order_r():
    exact_leaders, inertia_cases = 0, []
    Q = 2**192
    for r in range(3, 9):
        base = tuple(range(r))
        gapped = tuple(2 * j + 1 for j in base)
        mixed = tuple(1 + j + j // 2 for j in base)
        pairs = [(tuple(m + j for j in base), base) for m in range(1, 5)]
        pairs += [(gapped, mixed), (mixed, gapped), (gapped, gapped)]
        for I, J in pairs:
            first = (-1)**comb(r - 1, 2) * 2**(2 * r - 3) * alternant(I) * alternant(J)
            actual = det_poly(r, I, J, 2 * r - 1)
            require(actual == [0] * (2 * r - 1) + [first] and first != 0,
                    ("order-r", r, I, J, actual))
            exact_leaders += 1
        for I in (tuple(range(1, r + 1)), mixed, gapped):
            a = scaled_matrix(r, I, I, Q)
            leading = [1] + [det_int([v[:k] for v in a[:k]]) for k in range(1, r + 1)]
            require(all(leading), ("zero LDL pivot", r, I))
            negatives = sum(a * b < 0 for a, b in zip(leading, leading[1:]))
            require(negatives == (r - 1) // 2, ("inertia", r, I, negatives))
            inertia_cases.append({"r": r, "nodes": I, "negative_eigenvalues": negatives})
    return {"order_r_exact_leading_coefficients": exact_leaders,
            "inertia_at_x": "2^-192", "inertia_checks": inertia_cases}


def example():
    I, J = (1, 2, 3), (0, 1, 2)
    poly = det_poly(3, I, J, sum(I) + sum(J))
    require(poly == [0, 0, 0, 0, 0, -16, 19110, 938700, 15309000, 79380000], poly)
    values = {}
    for Q in (10000, 1000):
        v = Fraction(det_int(scaled_matrix(3, I, J, Q)), Q**(sum(I) + sum(J)))
        require(v == sum(Fraction(a, Q**k) for k, a in enumerate(poly)), Q)
        require((v < 0) == (Q == 10000), v)
        values[f"1/{Q}"] = str(v)
    return {"r": 3, "rows": I, "columns": J, "coefficients_ascending": poly,
            "exact_evaluations": values}


if __name__ == "__main__":
    print(json.dumps({"small_minors": check_small_minors(), **check_order_r(),
                      "source_witness": example()}, indent=2))
