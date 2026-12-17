"""Recheck Moser--Seiringer (2018) Eqs. (5.8), (5.9), and journal (3.7) in Arb.
See the derivation in LITERATURE.md. No dependence on the sharp proof.
"""

from flint import arb as R
from flint import ctx

if not __debug__:
    raise RuntimeError("The checks require assertions.")
ctx.prec = 180
pi = R.pi()


def parameters(m):
    c = 2 * (2 + m).sqrt() / ((1 + m) * m.sqrt())
    scale = (1 + m) ** 2 / (pi * m * m.sqrt() * (m + 2))
    return c, scale


def value_derivative(m, x):
    c, scale = parameters(m)
    r = (1 - x).sqrt()
    f = r.atanh() / r
    df = (f - 1 / x) / (2 * (1 - x))
    return (
        scale * (1 - c * x) * (1 + x * f),
        scale * ((1 - c * x) * (f + x * df) - c * (1 + x * f)),
    )


def maximum(m):
    c, _ = parameters(m)
    x0, x1 = R(1) / 10**10, R(1) / 4
    assert 0 < x0 and c * x1 < 1
    assert value_derivative(m, x0)[1] > 0
    assert value_derivative(m, x1)[1] < 0
    for _ in range(94):
        x = (x0 + x1) / 2
        d = value_derivative(m, x)[1]
        if d > 0:
            x0 = x
        else:
            assert d < 0
            x1 = x
    x = x0.union(x1)
    return value_derivative(m, x)[0], (x / (1 - c * x)).sqrt()


def ceiling_term(m):
    return (
        2 / pi * (1 + m) ** 2 * (1 / m.sqrt() - (m + 2).sqrt() * (1 / (1 + m)).asin())
    )


def report():
    v, k = maximum(R(1))
    assert R("0.43226247837953310") < v < R("0.43226247837953311")
    print("lambda(1) =", v)
    print("kappa maximizer =", k)
    for m, sign in [(R("1.73295274547"), -1), (R("1.73295274548"), 1)]:
        d = maximum(m)[0] + maximum(1 / m)[0] - 1
        print("Eq. (5.9), symmetric sum minus one at", m, "=", d)
        assert sign * d > 0
    for m, sign in [(R("7.18899205735"), -1), (R("7.18899205736"), 1)]:
        d = ceiling_term(m) + ceiling_term(1 / m) - 1
        print("Eq. (3.7) [preprint (3.6)], symmetric sum minus one at", m, "=", d)
        assert sign * d > 0


if __name__ == "__main__":
    report()
