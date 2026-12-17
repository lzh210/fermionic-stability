"""Integer check of the two compact quadratures in RectangleThreshold.lean.

The Taylor model is a quartic in two local coordinates in [-1,1].
All coefficients and errors use the unit 2**-100. The binary partition
is only a search aid. Each accepted leaf verifies its own error bound.
"""

import argparse
import heapq
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Certificate checks require assertions.")

UNIT = 1 << 100
GRID = 1 << 64
END = GRID - (1 << 24)
KEYS = [(i - j, j) for i in range(5) for j in range(i + 1)]
PAIRS = [
    [
        (KEYS.index((k, l)), KEYS.index((i - k, j - l)))
        for k in range(i + 1)
        for l in range(j + 1)
    ]
    for i, j in KEYS
]
ARC = [
    (701031028462, 579747993825),
    (916929918376, 1739243981475),
    (485132086496, 1739243981475),
    (4381161344, 27607047325),
    (18124404736, 193249331275),
    (32890157056, 579747993825),
    (6731624448, 193249331275),
    (71917568, 3312845679),
    (229769216, 16564228395),
    (45613056, 5521409465),
    (41943040, 9938537037),
    (4194304, 903503367),
    (33554432, 7529194725),
]


class Subdivide(Exception):
    """Denominator positivity has not been established on this box."""


def affine(x, a=0, b=0):
    return (x, a, b) + (0,) * 12


def degrees(p):
    return (
        abs(p[0]),
        abs(p[1]) + abs(p[2]),
        sum(map(abs, p[3:6])),
        sum(map(abs, p[6:10])),
        sum(map(abs, p[10:])),
    )


class Jet:
    __slots__ = ("p", "err")

    def __init__(self, p, err=0):
        self.p = p
        self.err = err

    def __add__(self, other):
        if type(other) is int:
            other = q(other)
        return Jet(tuple(a + b for a, b in zip(self.p, other.p)), self.err + other.err)

    __radd__ = __add__

    def __sub__(self, other):
        if type(other) is int:
            other = q(other)
        return Jet(tuple(a - b for a, b in zip(self.p, other.p)), self.err + other.err)

    def __rsub__(self, other):
        return q(other) - self

    def __mul__(self, other):
        if type(other) is int:
            other = q(other)
        p, r = self.p, other.p
        coeff = tuple(
            sum(p[i] * r[j] for i, j in pairs) // UNIT for pairs in PAIRS
        )
        a, b = degrees(p), degrees(r)
        tail = sum(a[i] * sum(b[5 - i :]) for i in range(1, 5))
        tail += (sum(a) + self.err) * other.err + self.err * sum(b)
        return Jet(coeff, 16 + tail // UNIT)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * other.inv()

    def size(self):
        return sum(map(abs, self.p)) + self.err

    def lower(self):
        return self.p[0] - sum(map(abs, self.p[1:])) - self.err

    def inv(self):
        low = self.lower()
        if low <= 0:
            raise Subdivide
        p = self.p
        r = [UNIT * UNIT // p[0]]
        for pairs in PAIRS[1:]:
            r.append(-sum(p[i] * r[j] for i, j in pairs if i) // p[0])
        z = Jet(tuple(r))
        residual = Jet(affine(UNIT)) - self * z
        return Jet(z.p, residual.size() * UNIT // low + 1)

    def root(self):
        if self.lower() <= 0:
            raise Subdivide
        p = self.p
        a = 1 << 110
        for _ in range(36):
            a = min(a, (a + p[0] * UNIT // a) // 2)
        r = [a]
        for k, pairs in enumerate(PAIRS[1:], 1):
            val = p[k] * UNIT - sum(r[i] * r[j] for i, j in pairs if i and j)
            r.append(val // (2 * a))
        z = Jet(tuple(r))
        if z.lower() <= 0:
            raise Subdivide
        residual = self - z * z
        return Jet(z.p, residual.size() * UNIT // z.lower() + 1)

    def arc(self):
        y = q(1, 2) - self
        z = Jet(affine(0))
        for a, b in reversed(ARC):
            z = q(a, b) + y * z
        return Jet(z.p, z.err + 2 * UNIT // 579168825 + 1)

    def buffer(self):
        return max(self.err, sum(map(abs, self.p[1:])) - self.p[0])

    def mean45(self):
        p = self.p
        return (
            45 * (p[0] + self.buffer())
            + 15 * (p[3] + p[5])
            + 9 * (p[10] + p[14])
            + 5 * p[12]
        )


@lru_cache(None)
def q(a, b=1):
    assert b > 0
    return Jet(affine(a * UNIT // b), 1)


def interval(lo, hi, den):
    assert lo <= hi and den > 0
    return Jet(affine(lo * UNIT // den), (hi - lo) * UNIT // den + 2)


def angle(t, y):
    z = y.root().inv()
    return z * (t * z).arc()


def sq(x):
    return x * x


def evaluate(heavy, s, u, *, q=q, interval=interval, numerator=False):
    pi = interval(3141592653589793238, 3141592653589793239, 10**18)
    if heavy:
        c = interval(931539511991609, 931539511991612, 10**15)
        d, e, rho = q(47, 200), q(1), q(7, 10)
        s0, s1, t0, t1 = q(7, 5), q(113, 100), q(8, 25), q(17, 20)
    else:
        c = interval(68460488008388, 68460488008391, 10**15)
        d, e, rho = q(31, 1000), q(0), q(2)
        s0, s1, t0, t1 = q(5), q(1), q(2), q(11, 20)
    k = (1 - sq(c)).root()
    U = (2 * (c / (1 + c))).root()
    V = (c * (1 - c)).root() / k
    w = 1 - s
    h = ((1 + c) * (U / k)).inv() * w
    s2, w2, h2 = sq(s), sq(w), sq(h)
    S = (sq(s0) * w2 + sq(s1) * s2).root()
    T = (sq(t0) * w2 + sq(t1) * s2).root()
    pos = q(34, 25) * e
    neg = w2 * ((4 * d).inv() + q(27, 100) * e)
    t = w2 / (4 * d * V)
    l2 = (pos + neg / sq(S)) / (2 * S)
    l0 = pos * S * q(1, 2) - (3 * neg) / (2 * S) + t / (2 * T) + w2 * l2
    lq = t * T * q(1, 2)

    def side(direction):
        v = s * h * direction
        z = s2 + h2 - 2 * v
        x = (w2 + z).root()
        a = s2 + sq(k) * w2
        return x, k * x, sq(c) * z, a + 2 * (1 - c) * (h2 - v), a + 2 * (1 + c) * (h2 - v)

    def gram(x, y):
        term = s / (sq(x) + sq(y) - 2 * sq(V) * s2) + (V * (x + y)).inv()
        return term / (x * y)

    def diag(data):
        x, m, X, a, b = data
        M = m + m
        y = 4 * X + sq(M)
        j = (l0 + l2 * (X - sq(m))) / M
        f = (l0 - l2 * (X + sq(m))) * angle(M, y)
        g = angle(m * b + m * a, a * b * y)
        return gram(x, x) * (2 * (j - f) + lq * ((M * a).inv() + (M * b).inv() - 2 * g))

    left, right = side(u), side(0 - u)
    x, m, _, a, b = left
    y, n, _, j, g = right
    M = m + n
    R = (sq(m) + sq(n)) * q(1, 2)

    def linear(t0, D, v):
        z = v * q(1, 2)
        return (l0 + l2 * (t0 - R + z)) * angle(M, D + sq(M)) - (l2 * z) / M

    def pole(D, A, B):
        return angle(m * B + n * A, A * B * (D + sq(M)))

    dot = sq(c) * (h2 - s2)
    D, F = 4 * sq(c) * s2, 4 * sq(c) * h2
    first = linear(dot, D, 4 * sq(k) * h2 * sq(u))
    second = linear(0 - dot, F, 4 * sq(k) * s2 * sq(u))
    lpart = pole(D, a, j) - pole(F, a, g)
    rpart = pole(F, b, j) - pole(D, b, g)
    cross = 2 * (first - second) + lq * (lpart - rpart)
    value = diag(left) + diag(right) + 2 * gram(x, y) * cross
    weight = (s2 + sq(rho) * w2) / (16 * pi * rho * sq(k) * (U * sq(U)))
    return weight * value if numerator else weight * value / w



class Slope:
    """Enclose the range and radial Lipschitz constant on the final strip."""

    __slots__ = ("v", "rate")

    def __init__(self, v, rate=0):
        self.v, self.rate = v, rate

    def __add__(self, other):
        r = slope_num(other) if type(other) is int else other
        return Slope(self.v + r.v, self.rate + r.rate)

    __radd__ = __add__

    def __sub__(self, other):
        r = slope_num(other) if type(other) is int else other
        return Slope(self.v - r.v, self.rate + r.rate)

    def __rsub__(self, other):
        return slope_num(other) - self

    def __mul__(self, other):
        r = slope_num(other) if type(other) is int else other
        rate = (self.v.size() * r.rate + self.rate * r.v.size()) // UNIT + 1
        return Slope(self.v * r.v, rate)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * other.inv()

    def inv(self):
        return Slope(self.v.inv(), self.rate * UNIT**2 // self.v.lower()**2 + 1)

    def root(self):
        return Slope(self.v.root(), self.rate * UNIT // min(UNIT, self.v.lower()) + 1)

    def arc(self):
        # W on [0,1] takes values in [0,2] and is 1-Lipschitz.
        # The geometric upper bound on its argument is proved in Lean.
        assert self.v.lower() > 0
        return Slope(Jet(affine(UNIT), UNIT), self.rate)


def slope_num(a, b=1):
    return Slope(q(a, b))


def slope_check(heavy):
    s = Slope(interval(END, GRID, GRID), UNIT)
    u = Slope(interval(-1, 1, 1))
    top = evaluate(heavy, s, u, q=slope_num,
                   interval=lambda *t: Slope(interval(*t)), numerator=True)
    cap = 549 if heavy else 1
    assert 0 <= top.rate <= cap * UNIT
    # The exact identity top(1,u) = 0 is proved separately in Lean.
    return Fraction(top.rate, UNIT), Fraction(2 * cap * (GRID - END), GRID)


def arc_check():
    """Both sides have degree at most 13. Check at 14 distinct rational points."""
    assert len(ARC) == 13
    a = [Fraction(n, d) for n, d in ARC]
    for j in range(14):
        u = Fraction(j, 13)
        y = Fraction(1, 2) - u
        p = sum(b * y**i for i, b in enumerate(a))
        g = sum(i * b * y**(i-1) for i, b in enumerate(a) if i)
        x = 2 * u - 1
        prev, t = 1, x
        for _ in range(12):
            prev, t = t, 2*x*t - prev
        assert u * p + (1-u*u) * g == 1 + t / 579168825


def box(heavy, rect):
    a, b, c, d = rect
    h = UNIT // (2 * GRID)
    s = Jet(affine((a + b) * h, (b - a) * h, 0))
    u = Jet(affine((c + d) * h, 0, (d - c) * h))
    return evaluate(heavy, s, u)


def area(rect):
    a, b, c, d = rect
    return (b - a) * (d - c)


def children(rect, kind):
    a, b, c, d = rect
    if kind == "s":
        m = (a + b) // 2
        assert a < m < b
        return (a, m, c, d), (m, b, c, d)
    assert kind == "u"
    m = (c + d) // 2
    assert c < m < d
    return (a, b, c, m), (a, b, m, d)


START = (0, END, 0, GRID)


def search(heavy, count):
    infinity = UNIT * 10**6
    tree = {}
    heap = []

    def score(rect):
        try:
            err = min(infinity, box(heavy, rect).buffer())
        except Subdivide:
            err = infinity
        return -err * area(rect), rect

    heapq.heappush(heap, score(START))
    for _ in range(count - 1):
        neg, rect = heapq.heappop(heap)
        options = {}
        for kind in ("s", "u"):
            pair = [score(child) for child in children(rect, kind)]
            options[kind] = (sum(item[0] for item in pair), pair)
        kind = max(options, key=lambda axis: options[axis][0])
        if 1000 * options[kind][0] <= 999 * neg:
            a, b, c, d = rect
            kind = "s" if 5 * (b - a) >= d - c else "u"
        tree[rect] = kind
        for item in options[kind][1]:
            heapq.heappush(heap, item)

    def path(rect):
        if rect not in tree:
            return "."
        kind = tree[rect]
        return kind + "".join(path(t) for t in children(rect, kind))

    return path(START)


def walk(path):
    stack = [START]
    for ch in path:
        assert stack
        rect = stack.pop()
        if ch == ".":
            yield rect
        else:
            stack.extend(reversed(children(rect, ch)))
    assert not stack


def panels(heavy, path):
    for rect in walk(path):
        model = box(heavy, rect)
        assert model.buffer() >= model.err >= 0
        yield rect, model.mean45()


def total(heavy, path):
    leaves = list(panels(heavy, path))
    a = sum(area(r) for r, _ in leaves)
    assert a == GRID * END
    upper = sum(area(r) * m for r, m in leaves)
    return Fraction(2 * upper, 45 * GRID**2 * UNIT)


def decimal_upper(x, digits=12):
    a = -(-x.numerator * 10**digits // x.denominator)
    return f"{a // 10**digits}.{a % 10**digits:0{digits}d}"


DEFAULT = Path(__file__).with_name("rectangles.json")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--search", type=int, nargs=2, metavar=("HEAVY", "LIGHT"))
    parser.add_argument("--path", type=Path, default=DEFAULT)
    args = parser.parse_args()
    if args.search:
        plan = {
            name: search(name == "heavy", n)
            for name, n in zip(("heavy", "light"), args.search)
        }
        args.path.write_text(json.dumps(plan, indent=2) + "\n")
    else:
        plan = json.loads(args.path.read_text())

    arc_check()
    print("Verified the degree-13 Chebyshev residual for the arc polynomial.")
    assert set(plan) == {"heavy", "light"}
    for name, path in plan.items():
        heavy = name == "heavy"
        bulk = total(heavy, path)
        rate, strip = slope_check(heavy)
        target = Fraction(594 if heavy else 33, 1000)
        assert bulk + strip < target
        print(
            f"{name}  boxes={path.count('.')}  bulk <= {decimal_upper(bulk)}  "
            f"slope <= {decimal_upper(rate, 6)}  strip <= {strip}  "
            f"sum <= {decimal_upper(bulk + strip)} < {target}"
        )
    slack = Fraction(24, 25)**2
    val = Fraction(235 + 594, 1000) + Fraction(75, 52) * Fraction(31 + 33, 1000)
    assert val < slack
    print(f"Combined bound {val} < (24/25)^2 with margin {slack - val}.")


if __name__ == "__main__":
    main()
