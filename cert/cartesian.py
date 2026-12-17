"""Verify the scalar inequalities in the Cartesian paper using rational numbers."""

import ast
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re

if __package__:
    from .polynomial import Poly
else:
    from polynomial import Poly

x = Poly([0, 1])

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "formal" / "Stability"
PLO = F("3.14159265358979323846")
PHI = F("3.14159265358979323847")
RLO = F("2.56170718852082")
RHI = F("2.56170718852083")


def atan(t, n):
    assert 0 <= t <= 1 and n > 0
    return sum((-1)**j * t**(2*j+1)/(2*j+1) for j in range(n))


def check_root():
    # Machin's formula, alternating sums at 1/5 and 1/239
    lower = 16*atan(F(1, 5), 16) - 4*atan(F(1, 239), 5)
    upper = 16*atan(F(1, 5), 17) - 4*atan(F(1, 239), 6)
    assert PLO < lower < upper < PHI
    lo, hi = RLO, RHI
    assert 2*(1+lo*lo)*(lo-PLO/2+atan(1/lo, 17)) < PLO*lo**2
    assert 2*(1+hi*hi)*(hi-PHI/2+atan(1/hi, 18)) > PHI*hi**2
    alo, ahi = F("13.6069656978993"), F("13.6069656978995")
    assert alo > hi*hi
    assert (alo-lo*lo)**2 < lo*lo*(1+lo*lo)
    assert (ahi-hi*hi)**2 > hi*hi*(1+hi*hi)
    assert 656234 < 100000*lo**2 < 100000*hi**2 < 656235
    assert 123329 < 20000*lo*(1+lo**2)/PHI
    assert 20000*hi*(1+hi**2)/PLO < 123330
    # The bulk and end-strip evaluations use intervals for a, b and pi.
    assert F("0.931539511991609") < alo/(1+alo) < ahi/(1+ahi) < F("0.931539511991612")
    assert F("0.068460488008388") < 1/(1+ahi) < 1/(1+alo) < F("0.068460488008391")
    assert F("3.141592653589793238") < PLO < PHI < F("3.141592653589793239")
    b = F(137, 2000)
    assert 1/(1+alo) < b
    assert 15*b <= 1+b
    assert 2*(1-b)/(2-b) > F(241, 250)
    assert F(126, 125)*b/(PLO*(1-b*b)) <= F(23, 1000)*F(241, 250)
    assert 2*lo*(PLO-3)/(3*PHI) > F(3, 40)
    assert 2*hi/(9*PLO) < F(7, 25)
    assert F(3, 40) < 4/PHI-1 < 4/PLO-1 < F(7, 25)


def lean_poly(module, name):
    text = (SOURCES / (module + ".lean")).read_text()
    match = re.search(rf"def {name} : IntPoly :=\s*(\[[^]]+\])", text)
    assert match
    return Poly(ast.literal_eval(match[1]))


def check_gap():
    n = lean_poly("RowPolys", "degreeOneNum")
    j = lean_poly("RowPolys", "degreeOneDen")
    g = lean_poly("GapInverse", "gapPolynomial")
    text = ROOT / "paper" / "cartesian_rows.tex"
    if not text.is_file():
        # The arXiv distribution places this directory next to main.tex.
        text = ROOT.parent / "main.tex"
    paper = text.read_text()
    for p in n, j, g:
        assert "(" + ",".join(map(str, p.c)) + ")" in paper
    assert "(1-X^2)/100$ times" in paper
    assert not any((j - (1000+4280*x**2)*(1-x**2)*(37+3*x**2)
                    - 40*x**3*(4115+3060*x**2)).c)
    assert n.value(0) == 0 and n.value(1) == j.value(1)
    for a, b in product((656234, 656235), (123329, 123330)):
        p = ((n.deriv()*j-n*j.deriv())*(100000+a*x**2)
             - 10*b*x**2*j**2)
        assert min(p.translated(0, F(2, 5))) >= 0
        assert min((-p.deriv()).translated(F(2, 5), F(1, 2))) >= 0
        for left, right in ((4, 6), (6, 7), (7, 8)):
            assert min((-p).translated(F(left, 8), F(right, 8))) >= 0
    diff = ((37+3*x**2)*j/40-n)*(109+27*x**2)/100-(1-x**2)*j
    assert not any((diff - (1-x**2)*g/100).c)
    assert min(g.translated(0, 1)) > 0
    cost = F(47, 200)+F(594, 1000)+F(75, 52)*(F(31, 1000)+F(33, 1000))
    assert cost == F(11977, 13000) < F(24, 25)**2


def check_shifts():
    # Combined signed multiplier with scale ten
    d = (2+x)*(1+x)**2
    n = 3*x*(1-x)/20
    assert min((d/50-n).translated(0, 1)) >= 0
    c = F(3, 125)*(1-x)*2+(x/21-F(1, 50))*d
    assert not any((c*5250 - Poly([42,-277,830,895,250])).c)
    assert 4*830*42 > 277**2
    m = x*(x+2)*(x+44)*5 - 14*(x-1)*(8*x+37)
    assert min(m.c) >= 0 and F(1, 21)-F(4, 225) > F(1, 50)
    # Trimer scale 9/4
    small = 3600*((1+(4*x/9)**2)*d**2-((1+x/18)*d-n)**2)
    assert not any((small - x*((11*x-3)**2*Poly([53,175,220,114])
                              + Poly([83,2,19,38,44,1146,5200,700]))).c)
    z = 1+x
    large = 22500*((1+(4*z/9)**2)*(2+z)**2
                   - ((1+z/18)*(2+z)+7*x/50)**2)
    assert large.d == 1 and large.c == (16875,47550,70609,32150,4375)


def main():
    check_root()
    print("Mass, angular row, light constant and moment enclosures passed.")
    check_gap()
    print("Twenty corner sign tests and the inverse-gap identity passed.")
    print("11977/13000 < (24/25)^2.")
    check_shifts()
    print("Four-body and trimer shift polynomials passed.")


if __name__ == "__main__":
    main()

