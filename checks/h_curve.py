"""Hardening pass: independent rebuild of Theorem C (F7) and Theorem D (degree-13 member).  6 December 2026.
Both maps are members of Gao's curve-type family (arXiv 2608.00222v2, Thm 4.11, n = 5, c = 1) and are handled by the same code:
  * the sweep and the twist polynomials E_i are rebuilt from the potential G2 (sympy);
  * polynomiality of the map (x^i | E_i o stage) and the x = 0 chart are checked by TRUNCATED WEIGHTED arithmetic
    (weights 1,2,3,4 on v1..v4, truncation at weight 4; no symbolic solve, no large expansion);
  * the Jacobian determinant is checked exactly at random rational points by forward-mode differentiation (dual numbers);
  * the fibre rule is checked by brute force over all targets of F_p^5 (p = 3, 5, 7; 11 with --p11), the map being evaluated
    through its compact form for x != 0 and through the x = 0 chart for x = 0;
  * the Hensel certificates are re-verified with an independently built Jacobian (sympy symbolic differentiation);
  * the rational witnesses are re-derived.
Prints PASS/FAIL; exits non-zero on failure."""
import sys, time, random, itertools
from fractions import Fraction as Fr
import sympy as sp
import numpy as np
from flint import nmod_poly, nmod_mat, fmpz_poly

random.seed(13071206)
T0 = time.time()
ok = True
P11 = "--p11" in sys.argv


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    sys.stdout.flush()
    ok = ok and bool(cond)


t, a, b, g = sp.symbols("t a b g")          # sweep parameters (second, third are a,b for F7 and e,l for degree 13)
gg, hh, kk, mm = sp.symbols("gg hh kk mm")  # twisted parameters: t = gg hh, a = gg^3 kk, b = gg^4 mm


def sweep_from(G2, H3, H4):
    G3 = 2*t*G2 + H3
    G4 = 3*t**2*G2 + H4
    X1 = sp.expand(-sp.Matrix([G2, G3, G4]).jacobian([t, a, b]).det())
    S = [sp.expand(e_) for e_ in (X1 + g, G2 + t*X1 + g*t, G3 + t**2*X1 + g*t**2, G4 + t**3*X1 + g*t**3)]
    E = []
    for i in range(4):
        q = sp.cancel(sp.expand(S[i].subs({t: gg*hh, a: gg**3*kk, b: gg**4*mm, g: gg}, simultaneous=True))/gg**(i + 1))
        assert sp.denom(sp.together(q)) == 1
        E.append(sp.Poly(sp.expand(q), gg, hh, kk, mm))
    return X1, S, E


# ---------------------------------------------------------------- truncated weighted polynomials in v1..v4 (weights 1,2,3,4)
WT = (1, 2, 3, 4)
WMAX = 4


def tw_mul(p, q):
    out = {}
    for m1, c1 in p.items():
        w1 = sum(e*w for e, w in zip(m1, WT))
        for m2, c2 in q.items():
            if w1 + sum(e*w for e, w in zip(m2, WT)) > WMAX:
                continue
            mo = tuple(x_ + y_ for x_, y_ in zip(m1, m2))
            out[mo] = out.get(mo, 0) + c1*c2
    return {m_: c for m_, c in out.items() if c != 0}


def tw_add(p, q, s=1):
    out = dict(p)
    for m_, c in q.items():
        out[m_] = out.get(m_, 0) + s*c
    return {m_: c for m_, c in out.items() if c != 0}


def tw_const(c):
    return {(0, 0, 0, 0): Fr(c)} if c != 0 else {}


def tw_compose(Epoly, theta):
    """E(theta(v)) truncated at weight 4; theta = list of 4 truncated polys"""
    maxd = [max(m_[i] for m_ in Epoly.monoms()) for i in range(4)]
    pw = []
    for i in range(4):
        tb = [tw_const(1)]
        for _ in range(maxd[i]):
            tb.append(tw_mul(tb[-1], theta[i]))
        pw.append(tb)
    acc = {}
    for mon, co in Epoly.terms():
        co = sp.Rational(co)
        term = tw_const(Fr(int(co.p), int(co.q)))
        for i in range(4):
            if mon[i]:
                term = tw_mul(term, pw[i][mon[i]])
        acc = tw_add(acc, term)
    return acc


def weight(m_):
    return sum(e*w for e, w in zip(m_, WT))


# ---------------------------------------------------------------- dual numbers (value, gradient in 5 variables), exact
class Dual:
    __slots__ = ("v", "d")

    def __init__(self, v, d=None):
        self.v = Fr(v); self.d = d if d is not None else [Fr(0)]*5

    def _c(self, o):
        return o if isinstance(o, Dual) else Dual(o)

    def __add__(self, o):
        o = self._c(o); return Dual(self.v + o.v, [x_ + y_ for x_, y_ in zip(self.d, o.d)])
    __radd__ = __add__

    def __sub__(self, o):
        o = self._c(o); return Dual(self.v - o.v, [x_ - y_ for x_, y_ in zip(self.d, o.d)])

    def __rsub__(self, o):
        return self._c(o) - self

    def __neg__(self):
        return Dual(0) - self

    def __mul__(self, o):
        o = self._c(o); return Dual(self.v*o.v, [x_*o.v + self.v*y_ for x_, y_ in zip(self.d, o.d)])
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = self._c(o); return Dual(self.v/o.v, [(x_*o.v - self.v*y_)/(o.v*o.v) for x_, y_ in zip(self.d, o.d)])

    def __pow__(self, n):
        r = Dual(1); bse = self
        while n:
            if n & 1: r = r*bse
            bse = bse*bse; n >>= 1
        return r


def det_frac(M):
    M = [row[:] for row in M]
    n = len(M); d = Fr(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if M[r][i] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i]/M[i][i]
            for c in range(i, n):
                M[r][c] -= f*M[i][c]
    return d


def poly_eval(Epoly, vals, one=1):
    maxd = [max(m_[i] for m_ in Epoly.monoms()) for i in range(4)]
    pw = []
    for i in range(4):
        tb = [one]
        for _ in range(maxd[i]):
            tb.append(tb[-1]*vals[i])
        pw.append(tb)
    acc = 0
    for mon, co in Epoly.terms():
        co = sp.Rational(co)
        term = Fr(int(co.p), int(co.q))
        for i in range(4):
            if mon[i]:
                term = term*pw[i][mon[i]]
        acc = acc + term
    return acc


# ---------------------------------------------------------------- generic treatment of one member
def treat(name, E, stage_fun, detJ_expected, diag_expected, Rcoeffs_modp, boundary_pred, primes):
    """stage_fun(v1,v2,v3,v4) -> (gamma, h, k, m) built with +,*,- only (works for truncated polys, duals, numpy arrays via wrappers)"""
    # (1) polynomiality and the x = 0 chart, truncated weighted arithmetic
    V = [{tuple(1 if j == i else 0 for j in range(4)): Fr(1)} for i in range(4)]

    class TW:
        def __init__(self, p): self.p = p
        def _c(self, o): return o if isinstance(o, TW) else TW(tw_const(Fr(o)))
        def __add__(self, o): return TW(tw_add(self.p, self._c(o).p))
        __radd__ = __add__
        def __sub__(self, o): return TW(tw_add(self.p, self._c(o).p, -1))
        def __rsub__(self, o): return TW(tw_add(self._c(o).p, self.p, -1))
        def __mul__(self, o): return TW(tw_mul(self.p, self._c(o).p))
        __rmul__ = __mul__
        def __pow__(self, n):
            r = TW(tw_const(1))
            for _ in range(n): r = r*self
            return r
        def __neg__(self): return TW(tw_add({}, self.p, -1))
    theta = [w_.p for w_ in stage_fun(*[TW(v_) for v_ in V])]
    comp = [tw_compose(E[i], theta) for i in range(4)]
    low_ok = all(weight(m_) >= i + 1 for i in range(4) for m_ in comp[i])
    check(low_ok, "%s: E_i o stage has no term of weight < i (i = 1..4): x^i divides E_i o stage, the map is polynomial" % name)
    chart = [{m_: c for m_, c in comp[i].items() if weight(m_) == i + 1} for i in range(4)]
    diag = [chart[i].get(tuple(1 if j == i else 0 for j in range(4)), Fr(0)) for i in range(4)]
    tri = all(all(m_[j] == 0 for j in range(i + 1, 4)) for i in range(4) for m_ in chart[i])
    check(tri and diag == [Fr(d_) for d_ in diag_expected], "%s: x = 0 chart is triangular with diagonal %s (expected %s): bijection onto c = 0"
          % (name, [str(d_) for d_ in diag], diag_expected))
    print("     x=0 chart: " + "; ".join("v%d = %s" % (i + 2, " + ".join("%s*%s" % (c, "".join("%s^%d" % (n_, e) for n_, e in zip(("y", "z1", "z2", "z3"), m_) if e))
                                                                     for m_, c in chart[i].items())) for i in range(4)))

    # (2) Jacobian determinant at random rational points (dual numbers, compact form, x != 0)
    def F_dual(pt):
        X = [Dual(pt[i], [Fr(1) if j == i else Fr(0) for j in range(5)]) for i in range(5)]
        x_, y_, z1_, z2_, z3_ = X
        th = stage_fun(x_*y_, x_*x_*z1_, x_*x_*x_*z2_, x_**4*z3_)
        out = [th[0]*x_]
        for i in range(4):
            out.append(poly_eval(E[i], th, Dual(1))/x_**(i + 1))
        return out
    dets = []
    for _ in range(3):
        pt = [Fr(random.randint(1, 3), random.randint(1, 2))] + [Fr(random.randint(-2, 2), random.randint(1, 2)) for _ in range(4)]
        out = F_dual(pt)
        dets.append(det_frac([o.d for o in out]))
    check(all(d_ == detJ_expected for d_ in dets), "%s: Jacobian determinant = %s exactly at 3 random rational points (forward-mode differentiation)" % (name, detJ_expected))

    # (3) brute force over F_p^5
    for p in primes:
        ts = time.time()
        ax = np.arange(p, dtype=np.int64)
        grids = [g_.reshape(-1) for g_ in np.meshgrid(*([ax]*5), indexing="ij")]
        x_, y_, z1_, z2_, z3_ = grids

        class MP:
            def __init__(self, v): self.v = v
            def _c(self, o):
                if isinstance(o, MP): return o
                o = Fr(o); return MP(np.full_like(x_, (o.numerator % p)*pow(o.denominator, -1, p) % p))
            def __add__(self, o): return MP((self.v + self._c(o).v) % p)
            __radd__ = __add__
            def __sub__(self, o): return MP((self.v - self._c(o).v) % p)
            def __rsub__(self, o): return MP((self._c(o).v - self.v) % p)
            def __mul__(self, o): return MP((self.v*self._c(o).v) % p)
            __rmul__ = __mul__
            def __pow__(self, n):
                r = MP(np.ones_like(x_))
                for _ in range(n): r = r*self
                return r
            def __neg__(self): return MP((-self.v) % p)
        th = [w_.v for w_ in stage_fun(MP(x_*y_ % p), MP(x_*x_ % p*z1_ % p), MP(x_*x_ % p*x_ % p*z2_ % p), MP(x_**4 % p*z3_ % p))]
        xinv = np.array([pow(int(v), -1, p) if v else 0 for v in range(p)], dtype=np.int64)[x_]
        outs = [th[0]*x_ % p]
        for i in range(4):
            maxd = [max(m_[j] for m_ in E[i].monoms()) for j in range(4)]
            pw = []
            for j in range(4):
                tb = [np.ones_like(x_)]
                for _ in range(maxd[j]):
                    tb.append(tb[-1]*th[j] % p)
                pw.append(tb)
            acc = np.zeros_like(x_)
            for mon, co in E[i].terms():
                co = sp.Rational(co)
                cc = (int(co.p) % p)*pow(int(co.q), -1, p) % p
                if cc == 0:
                    continue
                term = np.full_like(x_, cc)
                for j in range(4):
                    if mon[j]:
                        term = term*pw[j][mon[j]] % p
                acc = (acc + term) % p
            val = acc*pow_arr(xinv, i + 1, p) % p
            # x = 0: chart polynomial
            cv = np.zeros_like(x_)
            for m_, c in chart[i].items():
                cc = (c.numerator % p)*pow(c.denominator, -1, p) % p
                term = np.full_like(x_, cc)
                for src, e in zip((y_, z1_, z2_, z3_), m_):
                    for _ in range(e):
                        term = term*src % p
                cv = (cv + term) % p
            outs.append(np.where(x_ == 0, cv, val))
        key = np.zeros_like(x_)
        for o in outs:
            key = key*p + o
        cnt = np.bincount(key, minlength=p**5)
        # prediction
        mism = 0
        sizes = set()
        idx = 0
        for tg in itertools.product(range(p), repeat=5):
            c0 = tg[0]
            if c0 == 0:
                pred = boundary_pred(tg, p)
            else:
                Y = [c0**(i + 1)*tg[i + 1] % p for i in range(4)]
                R = nmod_poly(Rcoeffs_modp(Y, p), p)
                dR = R.derivative()
                pred = sum(1 for r in range(p) if int(R(r)) == 0 and int(dR(r)) != 0)
            if pred != cnt[idx]:
                mism += 1
            sizes.add(int(cnt[idx]))
            idx += 1
        check(mism == 0 and cnt.sum() == p**5, "%s: F_%d: fibre sizes over all %d targets equal the rule (simple roots of R in F_p; boundary formula); sizes met %s (%.0fs)"
              % (name, p, p**5, sorted(sizes), time.time() - ts))
    return chart


def pow_arr(arr, n, p):
    r = np.ones_like(arr)
    for _ in range(n):
        r = r*arr % p
    return r


# ---------------------------------------------------------------- Hensel certificates, independent Jacobian
def hensel_check(name, deg, R_sym, tsym, Ysyms, Yvals, p, pattern, fixed):
    """R_sym: sympy polynomial in tsym and Ysyms (monic of degree deg).  pattern: {m: number of roots of multiplicity m}.
    fixed: labels of unknowns held fixed, e.g. ['H2[0]', 'V[1]'].  Checks: pattern mod p is exactly `pattern`, system is square,
    Jacobian determinant is nonzero mod p."""
    Rp = sp.Poly(R_sym.subs(dict(zip(Ysyms, Yvals))), tsym, modulus=p)
    cst, fl = Rp.factor_list()
    cls = {}
    for f_, e_ in fl:
        cls[e_] = cls.get(e_, sp.Poly(1, tsym, modulus=p))*f_
    shape = {m_: cls[m_].degree() for m_ in cls if m_ > 1}
    if shape != pattern or any(m_ >= p for m_ in cls):
        return False, "pattern mod p is %s" % shape
    unknowns = []; vals = {}; prod = sp.Integer(1)
    for m_ in sorted(cls):
        H = cls[m_]
        k_ = H.degree()
        syms = [sp.Symbol(("V[%d]" if m_ == 1 else "H%d[%%d]" % m_) % i) for i in range(k_)]
        co = [int(c) % p for c in reversed(H.all_coeffs())]
        for i in range(k_):
            unknowns.append(syms[i]); vals[syms[i]] = co[i]
        prod = prod*(tsym**k_ + sum(syms[i]*tsym**i for i in range(k_)))**m_
    for ys, yv in zip(Ysyms, Yvals):
        unknowns.append(ys); vals[ys] = yv % p
    eqs = sp.Poly(sp.expand(prod - R_sym), tsym)
    eq_list = [eqs.coeff_monomial(tsym**i) for i in range(deg)]
    if eqs.degree() >= deg:
        return False, "not monic of the right degree"
    if any(int(sp.Integer(e_.subs(vals))) % p for e_ in eq_list):
        return False, "point does not satisfy the system mod p"
    free = [s_ for s_ in unknowns if s_.name not in fixed]
    if len(free) != deg or len(unknowns) - len(free) != len(fixed):
        return False, "system not square: %d unknowns free, %d equations" % (len(free), deg)
    J = [[int(sp.Integer(sp.diff(e_, s_).subs(vals))) % p for s_ in free] for e_ in eq_list]
    dt = int(nmod_mat(deg, deg, [x_ for row in J for x_ in row], p).det())
    return dt % p != 0, "det = %d mod %d" % (dt, p)


# =====================================================================================================  F7
print("=== F7")
G2_7 = a**2 + a + t*b + t**3
X1_7, S_7, E_7 = sweep_from(G2_7, a + t**3 + t**2*b, b + t**4)
check(sp.expand(sp.Matrix(S_7).jacobian([g, t, a, b]).det() - g) == 0, "F7: sweep determinant det dS/d(gamma,t,a,b) = gamma")


def stage7(v1, v2, v3, v4):
    gam = 1 - 61*v1 + 9012*v1*v1 + Fr(238, 19)*v1*v2 - Fr(35823670, 19)*v1*v1*v1 + 8*v3 + v4
    u1 = 1 + 59*v1 + v2 - 5178*v1*v1 + 19*v3
    u2 = -7*v1 - 27*v2
    u3 = -1 - 234*v1 - 5*v2
    return [gam, u1, u2, u3]


A_, B_, C_, D_, tt = sp.symbols("A B C D tt")
b7 = D_ - 3*B_*tt**2 + 2*A_*tt**3 - tt**4
a7 = C_ - 2*B_*tt + A_*tt**2 - tt**3 - tt**2*b7
RY7 = sp.expand(a7**2 + a7 + tt*b7 + tt**3 + A_*tt - B_)
RY7_poly = sp.Poly(RY7, tt)
RY7_coef = [sp.lambdify((A_, B_, C_, D_), RY7_poly.coeff_monomial(tt**i), "math") for i in range(13)]


def R7_modp(Y, p):
    return [int(f_(*Y)) % p for f_ in RY7_coef]


def bpred7(tg, p):
    return 2 if tg[1] % p else 1


vs = sp.symbols("v1 v2 v3 v4")
st7 = [sp.nsimplify(e_) for e_ in stage7(*vs)]
check(sp.expand(sp.Matrix(st7).jacobian(list(vs)).det()) == 119377 and 119377 == 19*61*103,
      "F7: stage has constant Jacobian determinant 119377 = 19*61*103 (Gao p. 29)")
treat("F7", E_7, stage7, Fr(119377), [1, 61, -103, -19], R7_modp, bpred7, [3, 5, 7] + ([11] if P11 else []))

rows7 = [(10, {2: 1}, 7, (0, 0, 2, 2), ["H2[0]", "V[0]", "V[1]"]), (9, {3: 1}, 7, (0, 0, 2, 6), ["H3[0]", "V[0]"]),
         (8, {2: 2}, 7, (0, 1, 1, 5), ["H2[0]", "H2[1]"]), (7, {3: 1, 2: 1}, 7, (1, 4, 6, 3), ["H3[0]"]),
         (6, {2: 3}, 7, (1, 2, 0, 4), ["H2[0]"]), (5, {3: 1, 2: 2}, 13, (11, 11, 8, 8), []), (4, {2: 4}, 7, (6, 6, 1, 0), [])]
for size, pat, p, Yv, fixed in rows7:
    good, info = hensel_check("F7", 12, RY7, tt, (A_, B_, C_, D_), Yv, p, pat, fixed)
    check(good and 12 - sum(m_*k_ for m_, k_ in pat.items()) == size,
          "F7 certificate, size %d: pattern %s at Y = %s mod %d, held fixed %s: square system, %s" % (size, pat, Yv, p, fixed, info))
for Yv, mult, size in (((0, 0, 0, 0), 5, 7), ((0, 0, -1, 0), 3, 9), ((-9, 0, -1, 9), 2, 10)):
    pol = sp.Poly(RY7.subs(dict(zip((A_, B_, C_, D_), Yv))), tt)
    fl = sp.factor_list(pol.as_expr(), tt)[1]
    mults = sorted([e_ for f_, e_ in fl for _i in range(sp.Poly(f_, tt).degree())], reverse=True)
    check(mults[0] == mult and all(m_ == 1 for m_ in mults[1:]) and len(mults) - 1 == size,
          "F7 rational witness Y = %s: one root of multiplicity %d, all other roots simple: size %d" % (Yv, mult, size))
check(sp.gcd(sp.Poly(RY7.subs({A_: 1, B_: 2, C_: -1, D_: 3}), tt), sp.Poly(sp.diff(RY7.subs({A_: 1, B_: 2, C_: -1, D_: 3}), tt), tt)).degree() == 0,
      "F7: R_Y squarefree at Gao's witness Y = (1,2,-1,3): size 12")
dR2 = sp.Poly(sp.diff(RY7, tt), tt, A_, B_, C_, D_)
check(all((int(c) - int(sp.Poly(tt**4 + B_*tt**2 + D_ + A_, tt, A_, B_, C_, D_).coeff_monomial(m_))) % 2 == 0 for m_, c in dR2.terms())
      and all(int(dR2.coeff_monomial(m_)) % 2 == 1 for m_ in ((4, 0, 0, 0, 0), (2, 0, 1, 0, 0), (0, 0, 0, 0, 1), (0, 1, 0, 0, 0))),
      "F7: R_Y' = t^4 + B t^2 + D + A modulo 2")

# =====================================================================================================  degree 13
print("=== degree 13")
f13 = t**13 - 10*t**3 + 9*t**2
G2_13 = f13 + t*a + b                       # here (a, b) play the roles of (e, l)
X1_13, S_13, E_13 = sweep_from(G2_13, a, b)
check(sp.expand(X1_13 - (8*t**2*a + 8*t*b - a + 8*t**14 - 13*t**12 - 80*t**4 + 72*t**3 + 30*t**2 - 18*t)) == 0,
      "degree 13: X1 = 8 t^2 e + 8 t l - e + 8t^14 - 13t^12 - 80t^4 + 72t^3 + 30t^2 - 18t   (the manuscript prints 8te: misprint)")
check(sp.expand(sp.Matrix(S_13).jacobian([g, t, a, b]).det() - g) == 0, "degree 13: sweep determinant = gamma")
th0 = {gg: 1, hh: 1, kk: 0, mm: 0}
dE = sp.Matrix([[sp.diff(E_13[i].as_expr(), s_).subs(th0) for s_ in (gg, hh, kk, mm)] for i in range(4)])
Lm = dE.inv()
Lexp = sp.Matrix([[-446, 674, -113, -114], [442, -668, 112, 113], [1, -2, 1, 0], [2, -3, 0, 1]])
check([E_13[i].as_expr().subs(th0) for i in range(4)] == [0, 0, 0, 0] and dE.det() == 1 and Lm == Lexp,
      "degree 13: E_i(1,1,0,0) = 0, det dE = 1, L = (dE)^(-1) has the rows printed in the manuscript")
Lr = [[Fr(int(Lexp[i, j])) for j in range(4)] for i in range(4)]


def stage13(v1, v2, v3, v4):
    eta = [v1, v2, v3 - 20448532*v1*v1, v4 + 419214679911064*v1*v1*v1 - 20245184*v1*v1 + 61185520*v1*v2]
    base = [1, 1, 0, 0]
    return [base[i] + Lr[i][0]*eta[0] + Lr[i][1]*eta[1] + Lr[i][2]*eta[2] + Lr[i][3]*eta[3] for i in range(4)]


us, vs_, ws, zs = sp.symbols("us vs ws zs")
R13_sym = tt**13 + us*tt**3 + vs_*tt**2 + ws*tt + zs


def R13_modp(Y, p):
    A1, B1, K1, L1 = Y
    co = [0]*14
    co[13] = 1; co[3] = (3*A1 - 10) % p; co[2] = (9 - 5*B1) % p; co[1] = (A1 + K1) % p; co[0] = (L1 - B1) % p
    return co


def bpred13(tg, p):
    if p == 3:      # 18 = 0: the chart reads p = j, q = jH, so j = p is forced (the formula j^2 = p^2 + 36q needs characteristic not 2, 3)
        return 2 if tg[1] % p else 1
    dl = (tg[1]*tg[1] + 36*tg[2]) % p
    return 1 + sum(1 for j in range(1, p) if (j*j - dl) % p == 0)


chart13 = treat("degree 13", E_13, stage13, Fr(1), [1, 1, 1, 1], R13_modp, bpred13, [3, 5, 7] + ([11] if P11 else []))
E0 = [sp.expand(E_13[i].as_expr().subs(gg, 0)) for i in range(4)]
check(E0 == [sp.expand(1 - 18*hh), sp.expand(hh - 9*hh**2), sp.expand(hh**2 + kk), sp.expand(9*hh**4 + hh**3 + mm)],
      "degree 13: gamma=0 chart: (p,q,r,s) = (j(1-18h), j^2(h-9h^2), j^3(h^2+k), j^4(9h^4+h^3+m)); so j^2 = p^2+36q and k, m are determined")
for size, pat, p, Yv, fixed in ((8, {3: 1, 2: 1}, 11, (2, 1, 10, 1), ["H2[0]"]), (7, {2: 3}, 11, (10, 1, 4, 5), ["H2[0]"]),
                                (11, {2: 1}, 7, (0, 0, 1, 1), ["H2[0]", "V[0]", "V[1]"]), (10, {3: 1}, 7, (0, 1, 3, 3), ["H3[0]", "V[0]"]),
                                (9, {2: 2}, 7, (1, 0, 1, 2), ["H2[0]", "H2[1]"])):
    good, info = hensel_check("deg13", 13, R13_sym, tt, (us, vs_, ws, zs), Yv, p, pat, fixed)
    check(good and 13 - sum(m_*k_ for m_, k_ in pat.items()) == size,
          "degree-13 certificate, size %d: pattern %s at (u,v,w,z) = %s mod %d, held fixed %s: square system, %s" % (size, pat, Yv, p, fixed, info))
# rational witnesses by linear algebra: prescribe the multiple roots, solve for (u,v,w,z)
def witness13(conds):
    """conds: list of (root, multiplicity); returns the multiplicity list of the resulting polynomial"""
    eqs = []
    for r0, m0 in conds:
        for k_ in range(m0):
            eqs.append(sp.diff(R13_sym, tt, k_).subs(tt, r0))
    sol = sp.solve(eqs, [us, vs_, ws, zs], dict=True)
    if not sol:
        return None
    pol = R13_sym.subs(sol[0])
    free = [s_ for s_ in (us, vs_, ws, zs) if s_ in pol.free_symbols]
    pol = pol.subs({s_: 1 for s_ in free})
    fl = sp.factor_list(pol, tt)[1]
    return sorted([e_ for f_, e_ in fl for _i in range(sp.Poly(f_, tt).degree())], reverse=True), sp.Poly(pol, tt).all_coeffs()[-4:]
for conds, top, size in (([(1, 2)], [2], 11), ([(1, 3)], [3], 10), ([(1, 2), (-1, 2)], [2, 2], 9), ([(1, 4)], [4], 9)):
    res = witness13(conds)
    mults, co = res
    check([m_ for m_ in mults if m_ > 1] == top and 13 - sum(top) == size,
          "degree-13 rational witness with multiple roots %s: pattern %s, size %d, (u,v,w,z) = %s" % (conds, top, size, co))
check(sp.gcd(sp.Poly(tt**13 - 1, tt), sp.Poly(13*tt**12, tt)).degree() == 0, "t^13 - 1 squarefree: size 13")
check(sp.expand(13*R13_sym - tt*sp.diff(R13_sym, tt) - (10*us*tt**3 + 11*vs_*tt**2 + 12*ws*tt + 13*zs)) == 0, "13R - tR' = 10ut^3 + 11vt^2 + 12wt + 13z")

print("elapsed %.1fs" % (time.time() - T0))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
