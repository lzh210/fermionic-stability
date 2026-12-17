"""Small exact univariate polynomial operations for the scalar checks."""

from fractions import Fraction as F
from math import comb, gcd, lcm

if not __debug__:
    raise RuntimeError("This proof requires assertions.")


class Poly:
    """An integer polynomial with a positive common denominator."""

    def __init__(self, coeff, denom=1):
        c = list(coeff)
        assert type(denom) is int and denom > 0 and all(type(k) is int for k in c)
        while len(c) > 1 and not c[-1]:
            c.pop()
        g = gcd(*c, denom)
        self.c = tuple(k // g for k in c)
        self.d = denom // g

    def __neg__(self):
        return Poly((-i for i in self.c), self.d)

    def __add__(self, other):
        v = poly(other)
        d = lcm(self.d, v.d)
        c = [0] * max(len(self.c), len(v.c))
        for x in self, v:
            for j, a in enumerate(x.c):
                c[j] += a * (d // x.d)
        return Poly(c, d)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        v = poly(other)
        c = [0] * (len(self.c) + len(v.c) - 1)
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(v.c):
                    c[i + j] += a * b
        return Poly(c, self.d * v.d)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        if n == 0:
            return poly(1)
        a = self ** (n // 2)
        b = a * a
        return b if n % 2 == 0 else b * self

    def __truediv__(self, n):
        assert type(n) is int and n > 0
        return Poly(self.c, self.d * n)

    def deriv(self):
        return Poly([i * x for i, x in enumerate(self.c) if i] or [0], self.d)

    def value(self, x):
        assert type(x) in (F, int)
        return sum(F(c, self.d) * x**i for i, c in enumerate(self.c))

    def translated(self, lo, hi, degree=None):
        """Coefficients of (1+t)^d p((lo+hi*t)/(1+t)), times self.d*n^d."""
        l, h = F(lo), F(hi)
        n = lcm(l.denominator, h.denominator)
        a = int(l * n)
        b = int(h * n)
        d = degree if degree is not None else len(self.c) - 1
        assert d >= len(self.c) - 1
        cs = [0]
        for j in range(d, -1, -1):
            coeff = (self.c[j] if j < len(self.c) else 0) * n ** (d - j)
            row = [coeff * comb(d - j, i) for i in range(d - j + 1)]
            if j != d:
                for i, x in enumerate(cs):
                    row[i] += a * x
                    row[i + 1] += b * x
            cs = row
        return cs


def poly(v):
    if isinstance(v, Poly):
        return v
    assert type(v) in (F, int)
    return Poly([v.numerator], v.denominator)
