"""Hardening pass, gao-fibres: independent helpers (6 December 2026).
Maps are rebuilt from the data printed in Gao, arXiv 2608.00222v2 (Sec. 7.1, Sec. 8, p. 29), typed again here,
with python-flint multivariate polynomials (the paper agent's scripts used sympy for the maps).
Nothing is imported from checks/orig."""
from flint import fmpq, fmpq_poly, fmpq_mpoly_ctx
import numpy as np


def Qf(a, b=1):
    return fmpq(a, b)


def exact_div(num, den):
    q, r = divmod(num, den)
    assert r == 0, "division not exact"
    return q


# ---------------------------------------------------------------- F4 (Gao Sec. 7.1)
def build_F4():
    ctx = fmpq_mpoly_ctx.get(("x", "y", "z", "t"), "lex")
    x, y, z, t = ctx.gens()
    gam = 1 + x*y + x**2*t
    u1 = 1 + x*z
    u2 = Qf(-7, 9) + Qf(22, 9)*x*y + Qf(8, 3)*x*z
    s = gam*u1
    a = gam*u2
    A = [Qf(1, 3)*s - Qf(4, 3)*s**2, Qf(2, 3)*s**2 - Qf(8, 9)*s**3, 2*s + Qf(7, 9)*s**3 - Qf(2, 3)*s**4]
    B = [s**2 - 1, s**3, s**4 + s**2 + 2]
    D = [1 + 0*s, s, s**2]
    S = [A[i] + a*B[i] + gam*D[i] for i in range(3)]
    C = gam*x
    F = [C, exact_div(S[0], C), exact_div(S[1], C**2), exact_div(S[2], C)]
    return ctx, F


# ---------------------------------------------------------------- F5 (Gao Sec. 8)
def build_F5():
    ctx = fmpq_mpoly_ctx.get(("x", "y", "z", "t"), "lex")
    x, y, z, t = ctx.gens()
    v1, v2, v3 = x*y, x**2*z, x**3*t
    gam = 1 + Qf(20, 29)*v1
    u1 = 1 - Qf(49, 29)*v1 + 8*v2
    u2 = 1 - Qf(69, 29)*v1 + 9*v2 + v3 + Qf(4197, 1682)*v1**2
    w1 = gam*u1
    w2 = gam**2*u2
    X1 = Qf(1, 29)*(160*w1**3 - 60*w1**2 - 240*w1*w2 + 51*w1 + 60*w2)
    X2 = Qf(1, 29)*(60*w1**4 - 20*w1**3 - 120*w2**2 + 51*w2)
    X3 = Qf(1, 29)*(-48*w1**5 + 15*w1**4 + 240*w1**3*w2 - 17*w1**3 - 60*w1**2*w2 - 240*w1*w2**2 + 51*w1*w2 + 30*w2**2)
    S = [X1 + gam, X2 + gam*w1, X3 + gam*w2]
    C = gam*x
    F = [C, exact_div(S[0], C), exact_div(S[1], C**2), exact_div(S[2], C**3)]
    return ctx, F


def mpoly_terms(P):
    """list of (exponent tuple, fmpq coefficient)"""
    return [(tuple(int(e) for e in m), c) for m, c in zip(P.monoms(), P.coeffs())]


def jacobian_det(ctx, F):
    """determinant of the Jacobian matrix of a list of mpolys, by cofactor expansion (exact)."""
    n = len(F)
    J = [[F[i].derivative(j) for j in range(n)] for i in range(n)]

    def det(M):
        if len(M) == 1:
            return M[0][0]
        tot = 0
        for j in range(len(M)):
            if M[0][j] == 0:
                continue
            minor = [row[:j] + row[j+1:] for row in M[1:]]
            term = M[0][j]*det(minor)
            tot = tot + term if j % 2 == 0 else tot - term
        return tot
    return det(J)


# ---------------------------------------------------------------- number field Q[s]/(phi)
class NFE:
    """element of Q[s]/(phi), phi an fmpq_poly (irreducible)"""
    __slots__ = ("phi", "v")

    def __init__(self, phi, v):
        self.phi = phi
        if not isinstance(v, fmpq_poly):
            v = fmpq_poly([v])
        self.v = v % phi

    def co(self, o):
        return o if isinstance(o, NFE) else NFE(self.phi, o)

    def __add__(self, o): return NFE(self.phi, self.v + self.co(o).v)
    __radd__ = __add__
    def __sub__(self, o): return NFE(self.phi, self.v - self.co(o).v)
    def __rsub__(self, o): return NFE(self.phi, self.co(o).v - self.v)
    def __neg__(self): return NFE(self.phi, -self.v)
    def __mul__(self, o): return NFE(self.phi, self.v*self.co(o).v)
    __rmul__ = __mul__

    def inv(self):
        g, a, _ = self.v.xgcd(self.phi)
        assert g.degree() == 0, "zero divisor"
        return NFE(self.phi, a*(1/g[0]))

    def __truediv__(self, o): return self*self.co(o).inv()
    def __rtruediv__(self, o): return self.co(o)*self.inv()

    def __pow__(self, n):
        r = NFE(self.phi, fmpq(1)); b = self
        while n:
            if n & 1: r = r*b
            b = b*b; n >>= 1
        return r

    def is_zero(self): return self.v == 0
    def __eq__(self, o): return (self - self.co(o)).is_zero()


def eval_terms(terms, pt, one):
    """evaluate a term list at a point with coordinates in any ring (one = its unit)"""
    n = len(pt)
    maxd = [max(m[i] for m, _ in terms) for i in range(n)]
    pw = []
    for i in range(n):
        tb = [one]
        for _ in range(maxd[i]):
            tb.append(tb[-1]*pt[i])
        pw.append(tb)
    acc = one - one
    for m, c in terms:
        v = one*c
        for i in range(n):
            if m[i]:
                v = v*pw[i][m[i]]
        acc = acc + v
    return acc


# ---------------------------------------------------------------- finite fields F_q, q = p or p^2, table arithmetic
class Fq:
    """F_p (k=1) or F_{p^2} = F_p[w]/(w^2 - nr) (k=2); elements are indices 0..q-1 (a + b*p <-> a + b w)."""

    def __init__(self, p, k=1):
        self.p, self.k = p, k
        self.q = p**k
        q = self.q
        if k == 1:
            a = np.arange(q)
            self.add = (a[:, None] + a[None, :]) % p
            self.mul = (a[:, None]*a[None, :]) % p
        else:
            nr = next(n for n in range(2, p) if pow(n, (p - 1)//2, p) == p - 1)
            self.nr = nr
            a0, a1 = np.arange(q) % p, np.arange(q)//p
            A0, A1, B0, B1 = a0[:, None], a1[:, None], a0[None, :], a1[None, :]
            self.add = ((A0 + B0) % p) + p*((A1 + B1) % p)
            self.mul = ((A0*B0 + nr*A1*B1) % p) + p*((A0*B1 + A1*B0) % p)
        self.neg = np.array([int(np.nonzero(self.add[i] == 0)[0][0]) for i in range(q)])
        self.inv = np.zeros(q, dtype=np.int64)
        for i in range(1, q):
            self.inv[i] = int(np.nonzero(self.mul[i] == 1)[0][0])

    def from_fmpq(self, c):
        return (int(c.p) % self.p)*pow(int(c.q), -1, self.p) % self.p

    def eval_terms(self, terms, grids):
        n = len(grids)
        maxd = [max(m[i] for m, _ in terms) for i in range(n)]
        pw = []
        for i in range(n):
            tb = [np.ones_like(grids[i])]
            for _ in range(maxd[i]):
                tb.append(self.mul[tb[-1], grids[i]])
            pw.append(tb)
        acc = np.zeros_like(grids[0])
        for m, c in terms:
            cc = self.from_fmpq(c)
            if cc == 0:
                continue
            v = np.full_like(grids[0], cc)
            for i in range(n):
                if m[i]:
                    v = self.mul[v, pw[i][m[i]]]
            acc = self.add[acc, v]
        return acc

    def fibre_counts(self, F_terms, nvars):
        """counts[c0*q^(n-1)+...] = number of source points in F_q^n mapping to the target; chunked over first coordinate"""
        q = self.q
        cnt = np.zeros(q**nvars, dtype=np.int64)
        ax = np.arange(q, dtype=np.int64)
        rest = [g.reshape(-1) for g in np.meshgrid(*([ax]*(nvars - 1)), indexing="ij")]
        for x0 in range(q):
            grids = [np.full_like(rest[0], x0)] + rest
            key = np.zeros_like(rest[0])
            for T in F_terms:
                key = key*q + self.eval_terms(T, grids)
            cnt += np.bincount(key, minlength=q**nvars)
        return cnt

    def poly_eval(self, coeffs, s):
        """coeffs: list of field indices, low degree first; Horner"""
        r = 0
        for c in reversed(coeffs):
            r = int(self.add[int(self.mul[r, s]), c])
        return r
