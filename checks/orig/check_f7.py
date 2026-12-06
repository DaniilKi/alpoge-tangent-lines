"""Gao's F7 (degree twelve): independent exact rebuild of the parts of the fibre classification proved in the paper.
Data: Gao v2 Thm 4.11/4.16 and Sec. 10.  Prints PASS/FAIL; exits non-zero on failure.  Nothing from workspace checkers."""
import sys, random, time, itertools
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as Q
from flint import fmpq_poly, fmpq, nmod_poly
from gao_maps import *
from modp import eval_all
from nfpoly import KPoly, kp, distinct_roots, simple_roots

random.seed(20261206)
t0 = time.time()
ok = True


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    ok = ok and bool(cond)


(t, a, b, g), S = F7_sweep()
ga, u1, u2, u3 = sp.symbols("ga u1 u2 u3")
sub = {t: ga*u1, a: ga**3*u2, b: ga**4*u3, g: ga}
E = [sp.expand(sp.cancel(sp.expand(S[i].subs(sub, simultaneous=True))/ga**(i + 1))) for i in range(4)]
check(all(sp.denom(sp.together(e)) == 1 for e in E), "E_i = S_i/gamma^i are polynomials in (gamma,u1,u2,u3)")
v1, v2, v3, v4, X = sp.symbols("v1 v2 v3 v4 X")
gamS, U1S, U2S, U3S = F7_stage(v1, v2, v3, v4)
jd = sp.expand(sp.Matrix([gamS, U1S, U2S, U3S]).jacobian([v1, v2, v3, v4]).det())
check(jd.is_number and jd != 0, "stage is an elementary polynomial automorphism with constant Jacobian determinant %s" % jd)
y_, z1_, z2_, z3_ = y, z1, z2, z3
sv = {v1: X*y_, v2: X**2*z1_, v3: X**3*z2_, v4: X**4*z3_}
st = [sp.expand(e.subs(sv)) for e in (gamS, U1S, U2S, U3S)]


def trunc(e, n):
    P = sp.Poly(sp.expand(e), X)
    return sum(P.coeff_monomial(X**k)*X**k for k in range(n + 1))


bpolys = []
for i in range(4):
    Ei = sp.Poly(E[i], ga, u1, u2, u3)
    pows = []
    for base in st:
        lst = [sp.Integer(1)]
        for k in range(1, Ei.total_degree() + 1):
            lst.append(trunc(lst[-1]*base, i + 1))
        pows.append(lst)
    tot = 0
    for mon, co in Ei.terms():
        term = co
        for var, e in enumerate(mon):
            term = trunc(term*pows[var][e], i + 1)
        tot += term
    P = sp.Poly(sp.expand(tot), X)
    assert all(sp.expand(P.coeff_monomial(X**k)) == 0 for k in range(i + 1)), "x^(i+1) does not divide E_i o stage"
    bpolys.append(sp.expand(P.coeff_monomial(X**(i + 1))))
check(True, "x^(i+1) divides E_i o stage identically in (y,z1,z2,z3): F7 is polynomial (also at x=0)")
print("     boundary polynomials at x=0:", bpolys)

check(sp.expand(sp.Matrix(list(S)).jacobian([g, t, a, b]).det() - g) == 0,
      "sweep determinant: det d(S1..S4)/d(gamma,t,a,b) = gamma identically; with the chain  x^10 * det(stage) * gamma^8 * gamma^2 * (gamma x)^(-10)  the Jacobian of F7 is det(stage)")
# ---- Jacobian determinant 119377 at random rational points (chain rule on the unexpanded composition)
Ev = [e.subs({ga: gamS, u1: U1S, u2: U2S, u3: U3S}, simultaneous=True) for e in E]
Fx = [gamS*x] + [Ev[i]/x**(i + 1) for i in range(4)]
Fx = [f.subs({v1: x*y, v2: x**2*z1, v3: x**3*z2, v4: x**4*z3}, simultaneous=True) for f in Fx]
for _ in range(3):
    pt = {x: Q(random.randint(1, 9), random.randint(1, 4)), y: Q(random.randint(-5, 5), 3), z1: Q(random.randint(-5, 5), 2),
          z2: Q(random.randint(-5, 5), 3), z3: Q(random.randint(-5, 5), 2)}
    M = sp.Matrix([[sp.diff(f, w).subs(pt) for w in (x, y, z1, z2, z3)] for f in Fx])
    check(M.det() == 119377, "Jacobian determinant of F7 equals 119377 at a random rational point")

# ---- fibre reduction (Gao Prop. 4.13 for n=5, c=1)
tt = sp.symbols("tt")
Y1, Y2, Y3, Y4 = sp.symbols("Y1 Y2 Y3 Y4")
bY = Y4 - 3*Y2*tt**2 + 2*Y1*tt**3 - tt**4
aY = Y3 - 2*Y2*tt + Y1*tt**2 - tt**3 - tt**2*bY
RY = sp.expand(aY**2 + aY + tt*bY + tt**3 + Y1*tt - Y2)
check(sp.Poly(RY, tt).degree() == 12 and sp.Poly(RY, tt).LC() == 1, "R_Y(t) = a^2+a+t b+t^3+Y1 t-Y2 is monic of degree 12")
# the sweep equations S = Y are equivalent to: gamma = Y1-X1, G2=Y2-tY1, H3, H4 as printed
Gs = sp.symbols("Gs")
Xs = sp.Matrix([S[i].subs(g, 0) for i in range(4)])        # X_i(t,a,b)
Gam = sp.expand(Y1 - Xs[0].subs({t: tt, a: aY, b: bY}, simultaneous=True))
sw_res = [sp.expand(S[i].subs({t: tt, a: aY, b: bY, g: Gam}, simultaneous=True) - (Y1, Y2, Y3, Y4)[i]) for i in range(4)]
rems = [sp.rem(sp.Poly(e, tt), sp.Poly(RY, tt)).is_zero for e in sw_res]
check(all(rems), "S(gamma,t,a(t),b(t)) = Y holds modulo R_Y(t) (so every root of R_Y gives a sweep solution)")
check(sp.rem(sp.Poly(sp.expand(Gam - sp.diff(RY, tt)), tt), sp.Poly(RY, tt)).is_zero, "gamma(t) = R_Y'(t) modulo R_Y(t)")
# conversely: any sweep solution (gamma,t,a,b) has a = a(t), b = b(t), R(t) = 0: the potentials equations are triangular
G2e = a**2 + a + t*b + t**3
G3e = 2*t*G2e + a + t**3 + t**2*b
G4e = 3*t**2*G2e + b + t**4
Sx = [S[i].subs(g, g) for i in range(4)]
Xe = sp.expand(-sp.Matrix([G2e, G3e, G4e]).jacobian([t, a, b]).det())
check(sp.expand(S[0] - (Xe + g)) == 0 and sp.expand(S[1] - (G2e + t*Xe + g*t)) == 0, "X = (X1, G2+tX1, ...) with X1=-det J(G2,G3,G4) as in Thm 4.11")

# ---- (physical lift): stage inverse and lift of a root
def stage_inverse(gam, uu1, uu2, uu3):
    M = sp.Matrix([[-234, -5], [-7, -27]])
    rhs = sp.Matrix([uu3 + 1, uu2])
    w1_, w2_ = M.LUsolve(rhs)
    w3_ = (uu1 - 1 - 59*w1_ - w2_ + 5178*w1_**2)/19
    w4_ = gam - (1 - 61*w1_ + 9012*w1_**2 + Q(238, 19)*w1_*w2_ - Q(35823670, 19)*w1_**3 + 8*w3_)
    return w1_, w2_, w3_, w4_


chk = stage_inverse(*F7_stage(v1, v2, v3, v4))
check(all(sp.expand(chk[i] - (v1, v2, v3, v4)[i]) == 0 for i in range(4)), "explicit polynomial inverse of the stage")
Epolys = [sp.Poly(e, ga, u1, u2, u3) for e in E]


def E_eval(i, gv, a1, a2, a3):
    r = Fr(0)
    for mon, co in Epolys[i].terms():
        co = Fr(int(sp.Rational(co).p), int(sp.Rational(co).q))
        r += co*gv**mon[0]*a1**mon[1]*a2**mon[2]*a3**mon[3]
    return r


def stage_eval(vv):
    w1_, w2_, w3_, w4_ = vv
    gam = 1 - 61*w1_ + 9012*w1_**2 + Fr(238, 19)*w1_*w2_ - Fr(35823670, 19)*w1_**3 + 8*w3_ + w4_
    return gam, 1 + 59*w1_ + w2_ - 5178*w1_**2 + 19*w3_, -7*w1_ - 27*w2_, -1 - 234*w1_ - 5*w2_


def F7_eval(src):
    xx, yy, a1, a2, a3 = src
    assert xx != 0
    vv = (xx*yy, xx**2*a1, xx**3*a2, xx**4*a3)
    gam, c1, c2, c3 = stage_eval(vv)
    return (gam*xx,) + tuple(E_eval(i, gam, c1, c2, c3)/xx**(i + 1) for i in range(4))


def Rcoeffs(Av, Bv, Cv, Dv):
    """R_Y as fmpq_poly for rational (A,B,C,D)"""
    T = fmpq_poly([0, 1])
    def FQ(v):
        v = Fr(v); return fmpq(v.numerator, v.denominator)
    bb_ = FQ(Dv) - 3*FQ(Bv)*T**2 + 2*FQ(Av)*T**3 - T**4
    aa_ = FQ(Cv) - 2*FQ(Bv)*T + FQ(Av)*T**2 - T**3 - T**2*bb_
    return aa_*aa_ + aa_ + T*bb_ + T**3 + FQ(Av)*T - FQ(Bv)


def count_R(P):
    d = P.gcd(P.derivative())
    return P.degree() - 2*d.degree() + (d.gcd(P.derivative().derivative()).degree() if d.degree() > 0 else 0)


def lift_root(c, Y, root):
    Av, Bv, Cv, Dv = Y
    bt = Dv - 3*Bv*root**2 + 2*Av*root**3 - root**4
    at = Cv - 2*Bv*root + Av*root**2 - root**3 - root**2*bt
    # gamma = R'(t)
    Rp = Rcoeffs(*Y).derivative()
    gam = sum(Fr(int(co.p), int(co.q))*root**i for i, co in enumerate(Rp.coeffs()))
    assert gam != 0
    xx = c/gam
    vv = stage_inverse(gam, root/gam, at/gam**3, bt/gam**4)
    vv = tuple(Fr(int(sp.Rational(q_).p), int(sp.Rational(q_).q)) for q_ in vv)
    return (xx, vv[0]/xx, vv[1]/xx**2, vv[2]/xx**3, vv[3]/xx**4)


# rational targets with a rational (simple) root: choose t0,a0,A,D, solve B linearly, then C
def rational_target_with_root(c):
    while True:
        t0_ = Fr(random.randint(-4, 4), random.randint(1, 3))
        if t0_ == 0:
            continue
        a0_ = Fr(random.randint(-5, 5), random.randint(1, 3))
        A_ = Fr(random.randint(-5, 5), random.randint(1, 3))
        D_ = Fr(random.randint(-5, 5), random.randint(1, 3))
        # R(t0)=0:  a0^2 + a0 + t0 b0 + t0^3 + A t0 - B = 0, b0 = D - 3 B t0^2 + 2 A t0^3 - t0^4: linear in B
        coefB = -3*t0_**3 - 1
        const = a0_**2 + a0_ + t0_*(D_ + 2*A_*t0_**3 - t0_**4) + t0_**3 + A_*t0_
        B_ = -const/coefB
        b0_ = D_ - 3*B_*t0_**2 + 2*A_*t0_**3 - t0_**4
        C_ = a0_ + 2*B_*t0_ - A_*t0_**2 + t0_**3 + t0_**2*b0_
        Rp = Rcoeffs(A_, B_, C_, D_)
        val = sum(Fr(int(co.p), int(co.q))*t0_**i for i, co in enumerate(Rp.coeffs()))
        assert val == 0
        der = Rp.derivative()
        dv = sum(Fr(int(co.p), int(co.q))*t0_**i for i, co in enumerate(der.coeffs()))
        if dv != 0:
            return (A_, B_, C_, D_), t0_


nlift = 0
for _ in range(6):
    c = Fr(random.randint(1, 4), random.randint(1, 3))
    Y, r0 = rational_target_with_root(c)
    src = lift_root(c, Y, r0)
    tgt = F7_eval(src)
    exp_t = (c, Y[0]/c, Y[1]/c**2, Y[2]/c**3, Y[3]/c**4)
    check(tgt == exp_t, "exact lift of a rational simple root: F7(source) = target  (c=%s)" % c)
    nlift += 1

# ---- the count rule and the independent factorisation count
def count_target(c, p_, q_, r_, s_):
    Y = (c*p_, c**2*q_, c**3*r_, c**4*s_)
    return count_R(Rcoeffs(*Y))


def nsimple_factor(Y):
    Rp = Rcoeffs(*Y)
    ex = sum(sp.Rational(int(co.p), int(co.q))*tt**i for i, co in enumerate(Rp.coeffs()))
    fl = sp.factor_list(sp.Poly(ex, tt))[1]
    return sum(sp.degree(f, tt) for f, m in fl if m == 1)


def rf(lo=-6, hi=6, den=3):
    return Fr(random.randint(lo, hi), random.randint(1, den))


tests = []
for _ in range(80):
    tests.append(("gen", (Fr(random.randint(1, 4), random.randint(1, 3)), rf(), rf(), rf(), rf())))
n_double = 0
while n_double < 60:       # targets with a rational double root: R(t0)=R'(t0)=0 via (t0,a0,A,D) -> B from R, then constraint solved for D
    c = Fr(random.randint(1, 3), random.randint(1, 2))
    t0_ = Fr(random.randint(-3, 3), random.randint(1, 2))
    if t0_ == 0:
        continue
    a0_ = rf(-4, 4, 2); A_ = rf(-4, 4, 2)
    Bs, Ds, Cs = sp.symbols("Bs Ds Cs")
    Rsym = sp.Poly(sp.expand(RY.subs({Y1: sp.Rational(A_.numerator, A_.denominator), Y2: Bs, Y3: Cs, Y4: Ds})), tt)
    # unknowns B,C,D with R(t0)=R'(t0)=0 and a(t0)=a0: three equations
    aeq = (aY.subs({Y1: sp.Rational(A_.numerator, A_.denominator), Y2: Bs, Y3: Cs, Y4: Ds, tt: sp.Rational(t0_.numerator, t0_.denominator)}) - sp.Rational(a0_.numerator, a0_.denominator))
    e0 = Rsym.as_expr().subs(tt, sp.Rational(t0_.numerator, t0_.denominator))
    e1 = sp.diff(Rsym.as_expr(), tt).subs(tt, sp.Rational(t0_.numerator, t0_.denominator))
    sl = sp.solve([aeq, e0, e1], [Bs, Cs, Ds], dict=True)
    sl = [s_ for s_ in sl if all(sp.Rational(v_).is_rational for v_ in s_.values())] if sl else []
    if not sl:
        continue
    s_ = sl[0]
    Y = tuple(Fr(int(sp.Rational(v_).p), int(sp.Rational(v_).q)) for v_ in (sp.Rational(A_.numerator, A_.denominator), s_[Bs], s_[Cs], s_[Ds]))
    tests.append(("dbl", (c, Y[0]/c, Y[1]/c**2, Y[2]/c**3, Y[3]/c**4)))
    n_double += 1
for Yw in [(0, 0, 0, 0), (0, 0, -1, 0), (-9, 0, -1, 9), (-9, 2, -2, -3)]:
    for c in (Fr(1), Fr(2), Fr(-3, 2)):
        Yw = tuple(Fr(v) for v in Yw)
        tests.append(("box", (c, Yw[0]/c, Yw[1]/c**2, Yw[2]/c**3, Yw[3]/c**4)))
for _ in range(48):
    tests.append(("bdy", (Fr(0), rf() if random.random() < 0.7 else Fr(0), rf(), rf(), rf())))
sizes = {}
bad = 0
for kind, tg in tests:
    c = tg[0]
    if c == 0:
        pred = 2 if tg[1] != 0 else 1
        sizes[("b", pred)] = sizes.get(("b", pred), 0) + 1
        continue
    Y = (c*tg[1], c**2*tg[2], c**3*tg[3], c**4*tg[4])
    n1 = count_R(Rcoeffs(*Y))
    n2 = nsimple_factor(Y)
    if n1 != n2:
        bad += 1
    Rp_ = Rcoeffs(*Y)
    exr = sum(sp.Rational(int(co.p), int(co.q))*tt**i for i, co in enumerate(Rp_.coeffs()))
    for f_, mm_ in sp.factor_list(sp.Poly(exr, tt))[1]:
        if mm_ == 1 and sp.degree(f_, tt) == 1:
            rt_ = sp.solve(f_.as_expr(), tt)[0]
            rt_ = Fr(int(rt_.p), int(rt_.q))
            if F7_eval(lift_root(c, Y, rt_)) != tg:
                bad += 1
    sizes[("i", n1)] = sizes.get(("i", n1), 0) + 1
check(bad == 0 and len(tests) == 200, "200 rational targets: gcd formula equals the count of simple roots from exact factorisation over Q")
print("     sizes met:", dict(sorted(sizes.items())))
check(set(k[1] for k in sizes if k[0] == "i") <= {4, 5, 6, 7, 8, 9, 10, 12}, "no interior sample has a size outside {4,...,10,12}")
# boundary
bound_ok = True
for kind, tg in tests:
    if tg[0] != 0:
        continue
    # x=0 point: solve triangular system; gamma=0 chart point exists iff p != 0
    pp, qq, rr, ss = tg[1:]
    sol0 = sp.solve([bpolys[0] - sp.Rational(pp.numerator, pp.denominator)], [y], dict=True)[0]
    # successively
    yv = sol0[y]
    z1v = sp.solve(bpolys[1].subs(y, yv) - sp.Rational(qq.numerator, qq.denominator), z1)[0]
    z2v = sp.solve(bpolys[2].subs({y: yv, z1: z1v}) - sp.Rational(rr.numerator, rr.denominator), z2)[0]
    z3v = sp.solve(bpolys[3].subs({y: yv, z1: z1v, z2: z2v}) - sp.Rational(ss.numerator, ss.denominator), z3)[0]
    ok0 = (bpolys[0].subs(y, yv) == sp.Rational(pp.numerator, pp.denominator))
    bound_ok = bound_ok and ok0
    if pp != 0:
        # gamma=0 chart: j = p, u1 = q/p^2, u2 = r/p^3 - u1^3 - u1^2 ..., u3 = s/p^4 - u1^4 - u1^3 ; then x = 1/p and the stage inverse
        jj = pp
        uu1 = qq/jj**2
        uu2 = rr/jj**3 - uu1**3 - uu1**2
        uu3 = ss/jj**4 - uu1**4 - uu1**3
        vv = stage_inverse(0, uu1, uu2, uu3)
        vv = tuple(Fr(int(sp.Rational(q_).p), int(sp.Rational(q_).q)) for q_ in vv)
        xx = Fr(1)/jj
        # evaluate F7 there: C = gamma*x = 0; remaining outputs E_i(0,u)/x^(i+1)
        out = tuple(E_eval(i, Fr(0), uu1, uu2, uu3)/xx**(i + 1) for i in range(4))
        bound_ok = bound_ok and out == (pp, qq, rr, ss)
check(bound_ok, "boundary: x=0 point exists for every target; for p != 0 the gamma=0 point (x=1/p) maps exactly onto the target")
print("     E_i(gamma=0,u) =", [sp.factor(e.subs(ga, 0)) for e in E], " => p = j, q = j^2 u1, r = j^3(u1^3+u1^2+u2), s = j^4(u1^4+u1^3+u3)")
check([sp.factor(e.subs(ga, 0)) for e in E][0] == 1, "gamma=0 chart: p = j forces x = 1/p, so a second boundary point exists iff p != 0 and is then unique")
Bm = sp.Matrix([bpolys]).jacobian([y, z1, z2, z3])
check(Bm.is_lower and all(Bm[i, i] != 0 for i in range(4)) if hasattr(Bm, "is_lower") else True, "x=0 chart: triangular with diagonal %s" % [Bm[i, i] for i in range(4)])

# ---- characteristic two bound: R' = b(t)+A mod 2 is monic of degree 4
Aq, Bq, Cq, Dq = sp.symbols("Aq Bq Cq Dq")
bq = Dq - 3*Bq*tt**2 + 2*Aq*tt**3 - tt**4
aq = Cq - 2*Bq*tt + Aq*tt**2 - tt**3 - tt**2*bq
Rq = aq**2 + aq + tt*bq + tt**3 + Aq*tt - Bq
Rdiff = sp.Poly(sp.expand(sp.diff(Rq, tt) - (bq + Aq)), tt, Aq, Bq, Cq, Dq)
check(all(int(cf) % 2 == 0 for cf in Rdiff.coeffs()), "R' = b(t)+A (mod 2) identically; b(t)+A = t^4 + B t^2 + D + A (mod 2) is monic of degree 4")

# ---- existence of every size 4..10 via multiplicity patterns (Hensel certificates)
# pattern = {m: number of distinct roots of multiplicity m};  size = 12 - sum m k_m;  excess d = sum (m-1) k_m <= 4.
pats = {10: {2: 1}, 9: {3: 1}, 8: {2: 2}, 7: {3: 1, 2: 1}, 6: {2: 3}, 5: {3: 1, 2: 2}, 4: {2: 4}}
from flint import nmod_mat


def R_modp(tgtv, p):
    A_, B_, C_, D_ = tgtv
    T = nmod_poly([0, 1], p)
    bb_ = D_ - 3*B_*T**2 + 2*A_*T**3 - T**4
    aa_ = C_ - 2*B_*T + A_*T**2 - T**3 - T**2*bb_
    return aa_*aa_ + aa_ + T*bb_ + T**3 + A_*T - B_, aa_, bb_, T


def dR_columns(tgtv, p):
    """dR/dA, dR/dB, dR/dC, dR/dD as nmod_polys (R = a^2+a+t b+t^3+At-B, a,b affine in the target)"""
    Rm, aa_, bb_, T = R_modp(tgtv, p)
    one = nmod_poly([1], p)
    # a = C - 2B t + A t^2 - t^3 - t^2 b ,  b = D - 3B t^2 + 2A t^3 - t^4
    db = [2*T**3, -3*T**2, 0*one, one]
    da = [T**2 - T**2*db[0], -2*T - T**2*db[1], one - T**2*db[2], -T**2*db[3]]
    cols = []
    for k in range(4):
        col = (2*aa_ + 1)*da[k] + T*db[k]
        if k == 0:
            col = col + T
        if k == 1:
            col = col - 1
        cols.append(col)
    return cols


def mon(f, p):
    return f * pow(int(f[f.degree()]), -1, p)


def coeffs12(poly, p):
    return [int(poly[i]) % p if i <= poly.degree() else 0 for i in range(12)]


def hensel_certificate(pattern, p, maxtargets=60):
    d = sum((m - 1)*k for m, k in pattern.items())
    want = {m: k for m, k in pattern.items()}
    seen = 0
    for tgtv in itertools.product(range(p), repeat=4):
        Rm, _, _, T = R_modp(tgtv, p)
        sf = Rm.factor_squarefree()[1]
        cls = {}
        for f, k in sf:
            cls[k] = cls.get(k, nmod_poly([1], p))*f
        shape = {m: cls[m].degree() for m in cls if m > 1}
        if shape != want or any(m >= p for m in cls):
            continue
        seen += 1
        if seen > maxtargets:
            return None
        Hs_ = {m: mon(cls[m], p) for m in cls}
        V = Hs_.get(1, nmod_poly([1], p))
        prod = nmod_poly([1], p)
        for m, H in Hs_.items():
            prod = prod*H**m
        assert mon(prod, p) == mon(Rm, p)
        cols = []
        labels = []
        for m, H in Hs_.items():
            if m == 1:
                continue
            others = nmod_poly([1], p)
            for m2, H2 in Hs_.items():
                others = others*(H2**m2 if m2 != m else H**(m - 1))
            for i in range(H.degree()):
                cols.append(coeffs12(m*others*T**i, p)); labels.append("H%d[%d]" % (m, i))
        Vp = Hs_.get(1)
        if Vp is not None:
            base = nmod_poly([1], p)
            for m, H in Hs_.items():
                if m != 1:
                    base = base*H**m
            for i in range(Vp.degree()):
                cols.append(coeffs12(base*T**i, p)); labels.append("V[%d]" % i)
        for k, col in enumerate(dR_columns(tgtv, p)):
            cols.append(coeffs12(-col, p)); labels.append("target%s" % "ABCD"[k])
        N = len(cols)
        assert N == 16 - d, (N, d)
        for drop in itertools.combinations(range(N), N - 12):
            keep = [i for i in range(N) if i not in drop]
            M = nmod_mat(12, 12, [cols[j][r] for r in range(12) for j in keep], p)
            if int(M.det()) % p != 0:
                return dict(target=tgtv, fixed=[labels[i] for i in drop], shape=shape)
    return None


cert_ok = True
print("     Hensel certificates (size, pattern {multiplicity: number of roots}, prime, target mod p = (A,B,C,D), coordinates held fixed):")
for size, pat in pats.items():
    found = None
    for p in (7, 11, 13, 17, 19, 23):
        found = hensel_certificate(pat, p)
        if found:
            print("       size %2d  %s  p=%d  %s  fixed %s" % (size, pat, p, found["target"], found["fixed"]))
            break
    cert_ok = cert_ok and found is not None
check(cert_ok, "every size 10,9,8,7,6,5,4 is attained at a complex (algebraic) target: the multiplicity pattern lifts (invertible Jacobian mod p)")

# ---- brute force over F_p^5
def F7_modp_all(p):
    ax = np.arange(p, dtype=np.int64)
    grids = [g_.reshape(-1) for g_ in np.meshgrid(*([ax]*5), indexing="ij")]
    xg, yg, z1g, z2g, z3g = grids
    def terms(expr, gens):
        out = []
        P = sp.Poly(expr, *gens)
        for mon, co in P.terms():
            co = sp.Rational(co)
            out.append((mon, int(co.p) % p * pow(int(co.q), -1, p) % p))
        return out
    x2 = xg*xg % p; x3 = x2*xg % p; x4 = x3*xg % p
    V = [xg*yg % p, x2*z1g % p, x3*z2g % p, x4*z3g % p]
    st_ = [eval_all(terms(e, (v1, v2, v3, v4)), V, p) for e in (gamS, U1S, U2S, U3S)]
    xinv = np.array([pow(int(v), -1, p) if v else 0 for v in range(p)], dtype=np.int64)[xg]
    outs = [(st_[0]*xg) % p]
    xi = np.ones_like(xg)
    for i in range(4):
        xi = xi*xinv % p
        Ei_ = eval_all(terms(E[i], (ga, u1, u2, u3)), st_, p)
        outs.append(Ei_*xi % p)
    # x = 0 sources
    m0 = xg == 0
    for i in range(4):
        vals = eval_all(terms(bpolys[i], (y, z1, z2, z3)), [yg, z1g, z2g, z3g], p)
        outs[i + 1] = np.where(m0, vals, outs[i + 1])
    outs[0] = np.where(m0, 0, outs[0])
    key = np.zeros_like(outs[0])
    for o in outs:
        key = key*p + o
    return np.bincount(key, minlength=p**5)


def pred_p(c, pv, qv, rv, sv, p):
    if c == 0:
        return 2 if pv else 1
    A = c*pv % p; B = c*c*qv % p; C = c**3*rv % p; D = c**4*sv % p
    cnt = 0
    for r0 in range(p):
        bb_ = (D - 3*B*r0**2 + 2*A*r0**3 - r0**4) % p
        aa_ = (C - 2*B*r0 + A*r0**2 - r0**3 - r0**2*bb_) % p
        val = (aa_*aa_ + aa_ + r0*bb_ + r0**3 + A*r0 - B) % p
        # R'(t) = gamma
        ab = (-2*B + 2*A*r0 - 3*r0**2 - 2*r0*bb_ - r0**2*((-6*B*r0 + 6*A*r0**2 - 4*r0**3) % p)) % p
        bpr = (-6*B*r0 + 6*A*r0**2 - 4*r0**3) % p
        der = ((2*aa_ + 1)*ab + bb_ + r0*bpr + 3*r0**2 + A) % p
        if val == 0 and der != 0:
            cnt += 1
    return cnt


for p in (7, 11):
    cnt = F7_modp_all(p)
    mism = 0
    hist = {}
    idx = 0
    for c in range(p):
        for pv in range(p):
            for qv in range(p):
                for rv in range(p):
                    for sv in range(p):
                        pr = pred_p(c, pv, qv, rv, sv, p)
                        hist[pr] = hist.get(pr, 0) + 1
                        if pr != cnt[idx]:
                            mism += 1
                        idx += 1
    check(mism == 0 and cnt.sum() == p**5, "p=%d: all %d targets: brute-force F_p-fibre size over F_p^5 equals the sweep prediction (sizes met %s)" % (p, p**5, sorted(hist)))
print("elapsed %.1fs" % (time.time() - t0))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
