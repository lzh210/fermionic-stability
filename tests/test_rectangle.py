"""Regression and corruption tests for the Cartesian arithmetic audit."""

import json
from fractions import Fraction as F

import pytest

from cert import rectangle as r


def test_arc_residual_and_mutation(monkeypatch):
    r.arc_check()
    arc = r.ARC.copy()
    n, d = arc[12]
    arc[12] = (n + 1, d)
    monkeypatch.setattr(r, "ARC", arc)
    with pytest.raises(AssertionError):
        r.arc_check()


def test_tiling():
    plan = json.loads(r.DEFAULT.read_text())
    assert set(plan) == {"heavy", "light"}
    for name, target in zip(["heavy", "light"], [150, 445]):
        path = plan[name]
        boxes = list(r.walk(path))
        assert len(boxes) == target
        assert sum(map(r.area, boxes)) == r.END * r.GRID
        assert all(0 <= a < b <= r.END and 0 <= c < d <= r.GRID
                   for a, b, c, d in boxes)
        for i, (a, b, c, d) in enumerate(boxes):
            for x, y, z, w in boxes[:i]:
                assert x >= b or y <= a or z >= d or w <= c
        for bad in [path[:-1], path + ".", "!" + path[1:]]:
            with pytest.raises(AssertionError):
                list(r.walk(bad))


@pytest.mark.parametrize("heavy", [True, False])
def test_quotient_bound(heavy):
    rate, strip = r.slope_check(heavy)
    assert strip == F(1098 if heavy else 2, 2**40)
    assert 0 < rate <= (549 if heavy else 1)
    if heavy:
        assert rate > 548


@pytest.mark.parametrize("heavy,name,ceiling",
                         [(True, "heavy", 590054985001), (False, "light", 31764333650)])
def test_bulk(heavy, name, ceiling):
    plan = json.loads(r.DEFAULT.read_text())
    actual = r.total(heavy, plan[name])
    assert ceiling - 1 < 10**12 * actual <= ceiling


def test_quartic_mean():
    # Integrate x^4+x^2*y^2+2y^4+3 plus an odd term with zero average.
    p = tuple(r.UNIT * {(0, 0): 3, (4, 0): 1, (2, 2): 1, (0, 4): 2,
                        (2, 1): -1}.get(ij, 0) for ij in r.KEYS)
    jet = r.Jet(p)
    # Nonnegativity buffer uses the sum of the absolute nonconstant coefficients.
    assert jet.buffer() == 2*r.UNIT
    assert F(jet.mean45(), 45*r.UNIT) == 3 + F(3, 5) + F(1, 9) + 2
    with pytest.raises(r.Subdivide):
        jet.inv()
    with pytest.raises(r.Subdivide):
        jet.root()



def test_grid_cut_rounding():
    """Reconstruct the printed preorder convention without calling children()."""
    plan = json.loads(r.DEFAULT.read_text())
    for name in ("heavy", "light"):
        todo = [(0, 2**64 - 2**24, 0, 2**64)]
        leaves, rounded = [], []
        for symbol in plan[name]:
            a, b, c, d = todo.pop()
            if symbol == ".":
                leaves.append((a, b, c, d))
                continue
            assert symbol in ("s", "u")
            x, y = (a, b) if symbol == "s" else (c, d)
            cut, rest = divmod(x + y, 2)
            assert x < cut < y
            if rest:
                rounded.append((symbol, x, y, cut))
            if symbol == "s":
                todo.extend([(cut, b, c, d), (a, cut, c, d)])
            else:
                todo.extend([(a, b, cut, d), (a, b, c, cut)])
        assert not todo and leaves == list(r.walk(plan[name]))
        if name == "heavy":
            assert rounded == [
                ("s", 18446742974181146625, 18446744073692774400, 18446743523936960512)
            ]
        else:
            assert not rounded
