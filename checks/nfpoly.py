"""Exact arithmetic in a number field K = Q[z]/(m) (m irreducible) and univariate polynomials over K.
Used to count distinct simple roots over the algebraic closure for algebraic targets."""
from flint import fmpq_poly, fmpq


class NF:
    __slots__ = ("m", "v")

    def __init__(self, m, v):
        self.m = m
        if not isinstance(v, fmpq_poly):
            v = fmpq_poly([v]) if not isinstance(v, (list, tuple)) else fmpq_poly(list(v))
        self.v = v % m

    def _c(self, o):
        return o if isinstance(o, NF) else NF(self.m, o)

    def __add__(self, o):
        o = self._c(o); return NF(self.m, self.v + o.v)
    __radd__ = __add__

    def __sub__(self, o):
        o = self._c(o); return NF(self.m, self.v - o.v)

    def __rsub__(self, o):
        o = self._c(o); return NF(self.m, o.v - self.v)

    def __neg__(self):
        return NF(self.m, -self.v)

    def __mul__(self, o):
        o = self._c(o); return NF(self.m, self.v * o.v)
    __rmul__ = __mul__

    def iszero(self):
        return self.v == 0

    def inv(self):
        g, s, _ = self.v.xgcd(self.m)
        assert g.degree() == 0, "not invertible (modulus reducible?)"
        return NF(self.m, s * (1 / g[0]))

    def __truediv__(self, o):
        return self * self._c(o).inv()

    def __pow__(self, n):
        r = NF(self.m, 1)
        b = self
        while n:
            if n & 1:
                r = r * b
            b = b * b
            n >>= 1
        return r

    def __eq__(self, o):
        return (self - self._c(o)).iszero()

    def __repr__(self):
        return "NF(%s)" % self.v


class Rat:
    """Rationals as a 'field' with the same interface as NF (for a uniform polynomial class)."""
    pass


def _zero_like(c):
    return c - c


class KPoly:
    """Polynomial over a field of Fractions-or-NF elements, coefficients low -> high."""

    def __init__(self, coeffs, one):
        self.one = one            # 1 of the field (NF element or Fraction)
        c = list(coeffs)
        while c and (c[-1] == 0 if not isinstance(c[-1], NF) else c[-1].iszero()):
            c.pop()
        self.c = c

    def deg(self):
        return len(self.c) - 1

    def _mk(self, c):
        return KPoly(c, self.one)

    def __add__(self, o):
        n = max(len(self.c), len(o.c)); z = self.one - self.one
        return self._mk([(self.c[i] if i < len(self.c) else z) + (o.c[i] if i < len(o.c) else z) for i in range(n)])

    def __neg__(self):
        return self._mk([-a for a in self.c])

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if not self.c or not o.c:
            return self._mk([])
        z = self.one - self.one
        r = [z] * (len(self.c) + len(o.c) - 1)
        for i, a in enumerate(self.c):
            for j, b in enumerate(o.c):
                r[i + j] = r[i + j] + a * b
        return self._mk(r)

    def scale(self, s):
        return self._mk([a * s for a in self.c])

    def derivative(self):
        return self._mk([a * i for i, a in enumerate(self.c)][1:])

    def divmod(self, o):
        q = [self.one - self.one] * max(len(self.c) - len(o.c) + 1, 0)
        r = list(self.c)
        lcinv = 1 / o.c[-1] if not isinstance(o.c[-1], NF) else o.c[-1].inv()
        while len(r) >= len(o.c) and r:
            d = len(r) - len(o.c)
            f = r[-1] * lcinv
            q[d] = f
            for i, b in enumerate(o.c):
                r[i + d] = r[i + d] - f * b
            # drop the leading (now zero) term and any further zeros
            r.pop()
            while r and (r[-1] == 0 if not isinstance(r[-1], NF) else r[-1].iszero()):
                r.pop()
        return self._mk(q), self._mk(r)

    def mod(self, o):
        return self.divmod(o)[1]

    def monic(self):
        if not self.c:
            return self
        lc = self.c[-1]
        inv = 1 / lc if not isinstance(lc, NF) else lc.inv()
        return self._mk([a * inv for a in self.c])

    def gcd(self, o):
        a, b = self, o
        while b.c:
            a, b = b, a.mod(b)
        return a.monic()

    def __call__(self, v):
        r = self.one - self.one
        for a in reversed(self.c):
            r = r * v + a
        return r

    def is_zero(self):
        return not self.c


def kp(coeffs, one):
    return KPoly(coeffs, one)


def distinct_roots(P):
    """number of distinct roots of P over the algebraic closure"""
    if P.deg() <= 0:
        return 0
    g = P.gcd(P.derivative())
    return P.deg() - g.deg()


def simple_roots(P):
    """number of roots of multiplicity exactly one: deg P - 2 deg g + deg gcd(g, P'')  (g = gcd(P,P'))"""
    g = P.gcd(P.derivative())
    h = g.gcd(P.derivative().derivative()) if g.deg() > 0 else g
    return P.deg() - 2 * g.deg() + (h.deg() if g.deg() > 0 else 0)
