"""Independent, non-rigorous cross-checks of published formulas and kernels."""

import argparse
import json
from math import asin, atan, atanh, cosh, pi, sin, sqrt, tanh
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar
from scipy.special import eval_legendre


if not __debug__:
    raise RuntimeError("The checks require assertions.")


def trimer(alpha):
    a = alpha / (1 + alpha)
    return 2 / (pi * a * a) * (a / sqrt(1 - a * a) - asin(a))


def log_kernel(z, alpha):
    a = alpha / (1 + alpha)
    x = a / cosh(z)
    y = atanh(x) / x - 1 if x > 0.001 else x * x * (1 / 3 + x * x * (1 / 5 + x * x / 7))
    return y / (pi * a * sqrt(1 - a * a))


def trimer_integral(alpha):
    return 2 * quad(log_kernel, 0.0, 30.0, args=(alpha,), epsabs=1e-13, epsrel=1e-13)[0]


def ms_integral(m, k):
    # Moser and Seiringer (2018), before performing the radial integral, (5.8).
    c = 2 * sqrt(2 + m) / ((1 + m) * sqrt(m))
    v = quad(
        lambda r: sqrt(r * r + k * k) / (1 + r * r + c * k * k) ** 2,
        0.0,
        np.inf,
        epsabs=2e-13,
        epsrel=2e-13,
    )[0]
    return 2 / pi * (1 + m) ** 2 / (m**1.5 * (2 + m)) * v


def ms_optimized(m):
    val = minimize_scalar(
        lambda k: -ms_integral(m, k),
        bounds=(0.0, 3.0),
        method="bounded",
        options={"xatol": 3e-11},
    )
    assert val.success and 0 < val.x < 2.99
    return -val.fun, val.x


def ms_unshifted(m):
    return sqrt(m + 2) * trimer(1 / m)


def radial_rows(c, X, ell):
    # Independent angular integration of the signed Laplace resolvent.
    # Set D=1 and integrate the original r' kernel over (r',cosine).
    r = X / sqrt(1 - c * c)
    C = 1 - X**2

    def radial(t):
        return quad(
            lambda y: (
                eval_legendre(ell, y)
                * 4
                * c
                * r
                * t
                * y
                / ((r * r + t * t + C) ** 2 - (2 * c * r * t * y) ** 2)
            ),
            0,
            1,
            epsabs=1e-15,
        )[0]

    return (r * r / pi) * quad(radial, 0.0, np.inf, epsabs=1e-14, epsrel=1e-12)[0]


def check_rows(c):
    err = []
    for X in [0.15, 0.5, 0.85, 0.99, 1.0]:
        r = X / sqrt(1 - c * c)
        theta = atan(c * r)
        h = 2 / (pi * c * c) * (c * r - theta)
        i3 = quad(lambda z: z * sin(z) ** 3, 0, theta)[0]
        h3 = 5 * r * i3 / (pi * c * sin(theta) ** 3) - 1.5 * h
        for ell, exact in [(1, h), (3, h3)]:
            err.append(abs(exact - radial_rows(c, X, ell)))
    return max(err)


def check_sine_and_gram():
    errors = []
    gram_errors = []
    for t in [0.05, 0.7, 1.8, 4.0, 7.0]:
        for xi in [0.04, 0.5, 1.3, 3.6]:
            val = quad(
                lambda v, t=t, xi=xi: (
                    (1 / cosh(t - v) - 1 / cosh(t + v)) / pi * sin(xi * v)
                ),
                0,
                60,
                epsabs=2e-13,
                epsrel=2e-13,
                limit=200,
            )[0]
            errors.append(abs(val - sin(xi * t) / cosh(pi * xi / 2)))
        for u in [0.2, 0.7, 2.0, 5.0]:

            def ff(z):
                return 2 * z / tanh(2 * z) if z else 1.0

            target = 2 / pi**2 * (ff(t + u) - ff(t - u))
            val = quad(
                lambda x, t=t, u=u: (
                    sin(x * t) * sin(x * u) / (pi * np.sinh(pi * x / 4) ** 2)
                ),
                0,
                45,
                epsabs=1e-13,
                epsrel=2e-13,
                limit=250,
            )[0]
            gram_errors.append(abs(target - val))
    return max(errors), max(gram_errors)


def report():
    critical = brentq(lambda x: trimer(x) - 1, 10, 16, xtol=2e-14)
    from_log = brentq(lambda x: trimer_integral(x) - 1, 10, 16, xtol=2e-14)
    ms_root = brentq(
        lambda m: ms_optimized(m)[0] + ms_optimized(1 / m)[0] - 1, 1.0, 2.0
    )
    ceiling = brentq(lambda m: ms_unshifted(m) + ms_unshifted(1 / m) - 1, 1.0, 10.0)
    val, k = ms_optimized(1.0)
    a = critical / (1 + critical)
    sine, gram = check_sine_and_gram()
    results = {
        "ms_5_8_equal_mass": val,
        "ms_optimizer_kappa": k,
        "ms_5_8_root": ms_root,
        "ms_reciprocal": 1 / ms_root,
        "ms_3_6_ceiling": ceiling,
        "trimer_from_formula": critical,
        "trimer_from_log_kernel": from_log,
        "max_abs_error_heavy_rows": check_rows(a),
        "max_abs_error_light_rows": check_rows(1 - a),
        "max_abs_error_sech_multiplier": sine,
        "max_abs_error_gram": gram,
    }
    assert abs(critical - from_log) < 1e-11
    assert 1.72 < ms_root < 1.75 and 7.18 < ceiling < 7.20
    assert max(v for k, v in results.items() if "error" in k) < 1e-10
    return results


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="compare without writing")
    args = cli.parse_args()
    path = Path(__file__).resolve().parents[1] / "results/known.json"
    values = report()
    txt = json.dumps(values, indent=2)
    print(txt)
    if args.check:
        reference = json.loads(path.read_text())
        if values.keys() != reference.keys():
            raise ValueError("different diagnostics in reference data")
        for key, val in values.items():
            # The location of the flat maximum is less well conditioned
            # than its value. Arb independently brackets the maximizer.
            tol = 2e-7 if key == "ms_optimizer_kappa" else 1e-10
            if not abs(val - reference[key]) < tol:
                raise ValueError(f"check {key} against {path.name}")
        print("Published-formula diagnostics reproduced within tolerance.")
    else:
        path.write_text(txt + "\n")
