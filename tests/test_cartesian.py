"""Independent physical-coordinate checks of the verified scalar integrals."""

import json
from fractions import Fraction as F

import numpy as np
import pytest

from cert import cartesian as exact
from cert import rectangle
from numerics import cartesian as num


def test_scalar_certificates():
    exact.main()


@pytest.mark.parametrize("heavy", [True, False])
def test_integrals(heavy):
    result = json.loads((num.ROOT / "results/cartesian.json").read_text())
    table = result["heavy" if heavy else "light"]
    tol = 1e-12
    assert abs(num.integral(heavy, 128)-table["quadrature"]["256"]) < tol
    assert table["quadrature"]["256"] < (0.590055 if heavy else 0.031765)
    for p in table["moments"]:
        assert p["192"]["error"] < tol
        assert p["96"]["error"] < tol


@pytest.mark.parametrize("heavy", [True, False])
def test_point_enclosure(heavy):
    for a, b in num.CASES:
        s, u = (F(str(t)) for t in (a, b))
        value = rectangle.evaluate(heavy, rectangle.q(s.numerator, s.denominator),
                                   rectangle.q(u.numerator, u.denominator))
        x = num.density(heavy, a, b)
        assert abs(x-value.p[0]/rectangle.UNIT) <= value.err/rectangle.UNIT+1e-13
        assert abs(x-num.density(heavy, a, -b)) < 1e-13


@pytest.mark.parametrize("heavy", [True, False])
def test_unscaled_majorant(heavy):
    for s, u in ((0.68, 0.78), (0.91, 1.0)):
        raw, majorant = num.physical(heavy, s, u, 84)
        assert 0 < raw < majorant
        assert abs(majorant-num.density(heavy, s, u)) < 1e-10
        for center in (0.2, 8.0):
            np.testing.assert_allclose(num.physical(heavy, s, u, 84, center),
                                       (raw, majorant), rtol=5e-12, atol=1e-14)

