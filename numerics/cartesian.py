"""Independent numerical checks of the Cartesian reduction.

One calculation integrates over physical spectator momentum directly. A
second uses closed moments of pairs of propagators with signed differences.
Both are floating point diagnostics. The rigorous bounds are in Lean.
"""

import argparse
import json
from pathlib import Path

import numpy as np
from numpy import arctan, pi, sqrt
from scipy.special import roots_legendre

ROOT = Path(__file__).resolve().parents[1]
ALPHA = 13.60696569789938775
CASES = ((0.22, -0.53), (0.46, 0.0), (0.68, 0.78), (0.82, -0.97),
         (0.91, 1.0), (0.97, -0.21))


def params(heavy):
    if heavy:
        return ALPHA/(1+ALPHA), 0.235, 1, 0.70, 1.4, 1.13, 0.32, 0.85
    return 1/(1+ALPHA), 0.031, 0, 2, 5, 1, 2, 0.55


def density(heavy, s, u):
    """Signed moment evaluation, implemented with vectors in the meridian plane."""
    c, d, e, rho, s0, s1, t0, t1 = params(heavy)
    s, u = np.broadcast_arrays(s, u)
    k = sqrt(1-c*c)
    U = sqrt(2*c/(1+c))
    V = sqrt(c*(1-c))/k
    w = 1-s
    A, B = np.hypot(s0*w, s1*s), np.hypot(t0*w, t1*s)
    P, N, Q = 1.36*e, w*w*(1/(4*d)+0.27*e), w*w/(4*d*V)
    l2 = (P+N/A**2)/(2*A)
    l0 = P*A/2-3*N/(2*A)+Q/(2*B)+w*w*l2
    lm = Q*B/2
    H = np.array([w*k/(U*(1+c)), np.zeros_like(s)])
    z = np.array([s*u, s*sqrt(1-u*u)])

    def dot(p, q):
        return p[0]*q[0]+p[1]*q[1]

    def sq(p):
        return dot(p, p)

    def moment(p, q, m, n):
        y = sq(p-q)/(m+n)**2
        x = sqrt(np.maximum(y, 1e-100))
        f = arctan(x)/x
        rem = np.where(y < 1e-4, 1/3-y/5+y*y/7-y**3/9,
                       (1-f)/np.maximum(y, 1e-100))
        i0 = f/(m+n)
        i2 = ((dot(p, q)-(m*m+n*n)/2)*i0
              - (m+n+(sq(p)-sq(q))*(m-n)*rem/(m+n)**2)/2)
        # Invert the two shifted poles individually for the inverse square.
        a, b = sq(p+H)+m*m, sq(q+H)+n*n
        t = m*b+n*a
        iv = sqrt(np.maximum(sq(b*(p+H)-a*(q+H)), 1e-100))/t
        im = arctan(iv)/(iv*t)
        return l0*i0+l2*i2+lm*im

    def pair(i, j):
        p, q = i*z-H, j*z-H
        r, t = sqrt(w*w+sq(p)), sqrt(w*w+sq(q))
        gram = (s/(r*r+t*t-2*(V*s)**2)+1/(V*(r+t)))/(r*t)
        return gram*sum(a*b*moment(a*c*p, b*c*q, k*r, k*t)
                        for a in (-1, 1) for b in (-1, 1))

    val = pair(1, 1)+pair(-1, -1)+2*pair(1, -1)
    return (s*s+(rho*w)**2)*val/(16*pi*rho*k**2*U**3*w)


def physical(heavy, s, u, order=64, center=1.0):
    """Integrate the original two-center quadratic expression over k+t.

    Return the densities before and after the three tangent inequalities.
    The first axis is along k. Use spherical angle integration and integrate
    the radius r with r = scale*(1+v)/(1-v) on -1 < v < 1.
    """
    c, d, e, rho, s0, s1, t0, t1 = params(heavy)
    kap, U = sqrt(1-c*c), sqrt(2*c/(1+c))
    K = (1/s-1)*center*kap/U
    omega = sqrt(c*(1-c))*center
    S0, S1 = center*u, center*sqrt(1-u*u)
    offset = K/(1+c)
    m = U**2*K**2
    v, weight = roots_legendre(order)
    scale = np.hypot(center, K)
    radius = scale*(1+v)/(1-v)
    radial = 2*scale*weight/(1-v)**2
    cosine = v[:, None]
    azcos = np.cos(pi*(np.arange(order)+0.5)/order)[None, :]
    perp = sqrt(1-cosine**2)*azcos
    angular = weight[:, None]*(2*pi/order)

    # q_i = k-(1-c)iS in the unscaled variables
    D = [sqrt((K-(1-c)*i*S0)**2+((1-c)*S1)**2+2*omega**2)
         for i in (1, -1)]
    F = np.array([[(1/(p*p+q*q-2*omega**2) + 1/(omega*(p+q)))
                   /(2*pi**2*p*q) for p in D] for q in D])

    def links(i, x0, x1, x2):
        y0, y1 = i*S0-offset, i*S1
        den = x2+y0*y0+y1*y1+m
        dot = x0*y0+x1*y1
        return c*dot/(pi**2*(den*den-4*c*c*dot*dot))

    # Physical tangent scales for the lengths D_out and |k+t|.
    a = np.hypot(s0*sqrt(m), s1*kap*center)
    b = np.hypot(t0*sqrt(m)/kap, t1*center)
    total, bound = 0.0, 0.0
    for r, dr in zip(radius, radial):
        x0, x1 = r*cosine-offset, r*perp
        x2 = r*r+offset**2-2*r*offset*cosine
        l, h = links(1, x0, x1, x2), links(-1, x0, x1, x2)
        quad = (F[0, 0]*l*l+2*F[0, 1]*h*l+F[1, 1]*h*h)/4
        measure = np.sum(quad*angular, axis=1)*dr*r*r
        dout = sqrt(kap**2*x2[:, 0]+m)
        positive = 1.36*e/m
        negative = 1/(4*d)+0.27*e
        pole = 1/(4*d*sqrt(c*(1-c)))
        total += measure @ (positive*dout-negative/dout+pole/r)
        bound += measure @ (positive*(a+dout**2/a)/2
                             - negative*(3-dout**2/a**2)/(2*a)
                             + pole*(1/b+b/r**2)/2)
    rk = rho*U*K/kap
    cauchy = 2*pi**2/rk * center**2 * (center**2+rk**2)
    jacobian = 2*pi*K*K * center*kap/(U*s*s)
    return np.array([total, bound])*cauchy*jacobian


def integral(heavy, order):
    u, w = roots_legendre(order)
    v = density(heavy, (1+u[:, None])/2, u)
    return float(w @ v @ w/2)


def compare(actual, reference):
    """Check the stored diagnostics up to roundoff, without rewriting them."""
    for name in ("heavy", "light"):
        a, b = actual[name], reference[name]
        if a["quadrature"].keys() != b["quadrature"].keys():
            raise ValueError("quadrature orders differ")
        for order, value in a["quadrature"].items():
            np.testing.assert_allclose(value, b["quadrature"][order], rtol=2e-12, atol=2e-13)
        if len(a["moments"]) != len(b["moments"]) or len(a["moments"]) != len(CASES):
            raise ValueError("missing test point")
        for x, y in zip(a["moments"], b["moments"]):
            if (x["s"], x["u"]) != (y["s"], y["u"]):
                raise ValueError("different test points")
            np.testing.assert_allclose(x["closed"], y["closed"], rtol=2e-12, atol=2e-13)
            for order in ("48", "96", "192"):
                for field in ("initial", "majorant", "error"):
                    np.testing.assert_allclose(x[order][field], y[order][field],
                                               rtol=2e-12, atol=2e-13)
            if not x["192"]["error"] < 1e-12:
                raise ValueError("physical-coordinate test failed")
    print("All direct integrals and closed moments agree with the reference data.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "results/cartesian.json")
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    record = {}
    for heavy, name in ((True, "heavy"), (False, "light")):
        points = []
        for s, u in CASES:
            reduced = float(density(heavy, s, u))
            row = {"s": s, "u": u, "closed": reduced}
            for order in (48, 96, 192):
                raw, upper = physical(heavy, s, u, order)
                row[str(order)] = {"initial": raw, "majorant": upper,
                                   "error": abs(reduced-upper)}
                if not 0 < raw < upper:
                    raise ValueError(f"unexpected sign at {name}, {s}, {u}, order {order}")
            points.append(row)
        table = {str(n): integral(heavy, n) for n in (8, 16, 32, 64, 128, 256)}
        print(name, table)
        print("max point discrepancies", [max(p[str(n)]["error"] for p in points)
                                          for n in (48, 96, 192)])
        record[name] = {"moments": points, "quadrature": table}
    if args.check:
        compare(record, json.loads(args.output.read_text()))
    else:
        args.output.write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()

