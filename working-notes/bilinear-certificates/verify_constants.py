"""Exact arithmetic in the quadratic optimization and the rank-class example."""
from fractions import Fraction as F

linear = F(1, 4) - F(61, 60) / 8
assert linear == F(59, 480)
assert 4 * F(3481, 15360) == 60 * linear**2
assert 4 * F(19, 128) < 40 * linear**2
a, b = (0, 1, 4), (1, 2, 4)
assert {x for x, y in zip(a, b) if x == y} == {4}
assert set(a) & set(b) == {1, 4}
print("Variance coefficients verified. At zero shift the rank class is {4}, the full intersection is {1, 4}.")
