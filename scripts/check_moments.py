"""Run with sage -python check_moments.py. All counts use integer arithmetic."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

import numpy as np
from sage.all import GF, Matrix, Partitions


def directions(p):
    return [(1, x, y) for x, y in product(range(p), repeat=2)] + [
        (0, 1, y) for y in range(p)
    ] + [(0, 0, 1)]


def veronese(point):
    x, y, z = point
    return (x*x, y*y, z*z, x*y, x*z, y*z)


def masks_and_moments():
    p = 3
    rows = [veronese(point) for point in directions(p)]
    M = len(rows)
    total = p**6
    mask_counts = Counter()
    for coeff in product(range(p), repeat=6):
        mask = sum(1 << i for i, row in enumerate(rows)
                   if sum(a*b for a, b in zip(coeff, row)) % p == 2)
        mask_counts[mask] += 1
    pair_counts = Counter()
    for x, cx in mask_counts.items():
        for y, cy in mask_counts.items():
            pair_counts[x & y] += cx * cy
    containment = [mask_counts[i] for i in range(1 << M)]
    for i in range(M):
        for mask in range(1 << M):
            if not mask & (1 << i):
                containment[mask] += containment[mask | (1 << i)]
    a = Fraction(1, 3)
    rho = a*a
    for size in range(1, 7):
        subsets = [mask for mask in range(1 << M) if mask.bit_count() == size]
        for power, counts in [(1, mask_counts), (2, pair_counts)]:
            left = sum(containment[mask]**power for mask in subsets)
            right = sum(c * comb(mask.bit_count(), size) for mask,c in counts.items())
            assert left == right
    for order in (4, 6):
        direct = sum(c*(mask.bit_count()-M*rho)**order
                     for mask, c in pair_counts.items()) / total**2
        # Independent joint-probability expansion of raw X^j using all surjections.
        raw = []
        for j in range(order+1):
            moment = Fraction(0)
            for m in range(j+1):
                onto = sum((-1)**(m-i)*comb(m,i)*i**j for i in range(m+1))
                moment += onto * Fraction(sum(n*n for mask,n in enumerate(containment)
                                             if mask.bit_count() == m), total**2)
            raw.append(moment)
        assert direct == sum(comb(order,j)*(-M*rho)**(order-j)*raw[j]
                             for j in range(order+1))
        expected_direct = {4: Fraction(3952, 729), 6: Fraction(26054704, 531441)}
        assert direct == expected_direct[order]
        print(f"F3, k=2, central moment {order}: {direct}")
        # Direct and expanded centred products for every multiplicity partition.
        for part in Partitions(order):
            degrees = list(map(int, part))
            indices = list(range(len(degrees)))
            expanded = Fraction(0)
            for subset in range(1 << len(indices)):
                factors = [((1-rho)**a_j - (-rho)**a_j) if subset & (1 << i)
                           else (-rho)**a_j for i,a_j in enumerate(degrees)]
                expanded += prod(factors)*Fraction(containment[subset]**2,total**2)
            observed = sum(c*prod((int(bool(mask & (1 << i)))-rho)**a_j
                                  for i,a_j in enumerate(degrees))
                           for mask,c in pair_counts.items()) / total**2
            assert observed == expanded
    for size in (4, 6):
        subsets = list(combinations(range(M), size))
        dependent = sum(Matrix(GF(p), [rows[i] for i in ids]).rank() < size
                        for ids in subsets)
        assert 0 < dependent < len(subsets)
        expected_dep = {4: (13, 715), 6: (546, 1716)}
        assert (dependent, len(subsets)) == expected_dep[size]
        print(f"F3, dependent {size}-subsets: {dependent}/{len(subsets)}")
    # Four collinear projective points give a genuine failure of independence.
    line = sum(1 << i for i, point in enumerate(directions(p)) if point[2] == 0)
    assert Fraction(containment[line],total) != a**4


def arrangement_sums():
    p = 11
    field = GF(p)
    candidates = directions(p)
    Random(36).shuffle(candidates)
    rows = []
    for point in candidates:
        row = veronese(point)
        if all(Matrix(field, [*selected, row]).rank() == len(selected)+1
               for selected in combinations(rows, min(5, len(rows)))):
            rows.append(row)
            if len(rows) == 8:
                break
    assert len(rows) == 8
    conic = [veronese((1,t,t*t % p)) for t in range(8)]
    assert Matrix(field, conic).rank() == 5
    characters = np.array([0] + [1 if pow(i,(p-1)//2,p)==1 else -1
                                  for i in range(1,p)], dtype=np.int64)
    forms = np.asarray(rows + conic, dtype=np.int64).T
    sums = [0,0,0,0]
    for start in range(0, p**6, 24000):
        ix = np.arange(start, min(start+24000,p**6), dtype=np.int64)
        coefficients = np.stack([(ix//p**i) % p for i in range(6)], axis=1)
        values = coefficients @ forms % p
        signs = characters[values]
        parts = [signs[:,:8].prod(axis=1), signs[:,8:].prod(axis=1),
                 (values[:,0] == 0)*signs[:,1:7].prod(axis=1),
                 signs[:,:7].prod(axis=1)]
        for i, part in enumerate(parts):
            sums[i] += int(part.sum())
    generic, nongeneric, restricted, odd = sums
    assert all(s % (p-1) == 0 for s in sums)
    assert generic**2 <= (p-1)**2 * comb(6,5)**2 * p**5
    assert restricted**2 <= (p-1)**2 * comb(4,4)**2 * p**4
    assert odd == 0
    assert generic != 0 and nongeneric != generic
    assert [s//(p-1) for s in sums] == [-484, 2057, 121, 0]
    print("F11 projective sums (generic 8, conic 8, one zero and 6 characters, odd 7):",
          [s//(p-1) for s in sums])


def extension_field_check():
    # Six points on a projective line in characteristic three. Its
    # quadratic restrictions run over exactly the three free coefficients.
    field = GF(27, name='v')
    elements = list(field)
    coords = elements[:6]
    counts = Counter()
    for linear, quadratic in product(elements, repeat=2):
        offsets = [linear*x + quadratic*x*x for x in coords]
        counts[len(set(offsets)) == len(coords)] += 1
        if len(set(offsets)) == len(coords):
            character_sum = sum(0 if value == 0 else
                                (1 if value.is_square() else -1)
                                for constant in elements
                                for value in [prod(constant+a for a in offsets)])
            assert character_sum**2 <= 25*27
    assert 0 < counts[False] <= comb(6,2)*27
    assert counts[False] + counts[True] == 27**2
    assert (counts[True], counts[False]) == (390, 339)
    print("F27, shift complements with distinct/colliding offsets:",
          counts[True], counts[False])


if __name__ == "__main__":
    masks_and_moments()
    arrangement_sums()
    extension_field_check()
