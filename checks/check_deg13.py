"""Degree-13 member of Gao's curve-type family: independent rebuild (sweep, stage, Jacobian, fibre rule, spectrum).
Prints PASS/FAIL; exits non-zero on failure.  The map is built from the data in deg13_build.py and the stage recipe;
no number is taken from the workspace checkers (the stage coefficients are re-derived and printed)."""
import sys, random, time, itertools
from fractions import Fraction as Fr
import numpy as np
import sympy as sp
from sympy import Rational as Q
from flint import fmpq_poly, fmpq, nmod_poly, nmod_mat
from deg13_build import *
from modp import eval_all

random.seed(20261206)
t0 = time.time()
ok = True


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    ok = ok and bool(cond)


M = sp.Matrix(E).jacobian(th).subs(theta0)
L = M.inv()
check(M.det() == 1 and [ei.subs(theta0) for ei in E] == [0, 0, 0, 0], "E_i vanish at (gamma,h,k,m)=(1,1,0,0) and det dE = 1")
a1, b1, b2, b3 = sp.symbols("a1 b1 b2 b3")
eta_s = sp.Matrix([v1, v2, v3 + a1*v1**2, v4 + b1*v1**3 + b2*v1**2 + b3*v1*v2])


def trunc(e_, n=4):
    P = sp.Poly(sp.expand(e_), X)
    return sum(P.coeff_monomial(X**kk)*X**kk for kk in range(n + 1))


def series_E(thv):
    thX = [sp.expand(c.subs({v1: X*v1, v2: X**2*v2, v3: X**3*v3, v4: X**4*v4}, simultaneous=True)) for c in thv]
    out = []
    for i in range(4):
        Ei = sp.Poly(E[i], ga, h, k, m)
        pows = []
        for base in thX:
            lst = [sp.Integer(1)]
            for kk in range(1, Ei.total_degree() + 1):
                lst.append(trunc(lst[-1]*base))
            pows.append(lst)
        tot = 0
        for mon, co in Ei.terms():
            term = co
            for var, ex in enumerate(mon):
                term = trunc(term*pows[var][ex])
            tot += term
        out.append(sp.Poly(sp.expand(tot), X))
    return out


Ser = series_E(sp.Matrix([1, 1, 0, 0]) + L*eta_s)
eqs = []
for i in range(4):
    for w in range(i + 1):
        c = sp.expand(Ser[i].coeff_monomial(X**w))
        if c != 0:
            eqs += sp.Poly(c, v1, v2, v3, v4).coeffs()
sol = sp.solve(eqs, [a1, b1, b2, b3], dict=True)
check(len(sol) == 1, "weight-by-weight stage corrections exist and are unique: %s" % sol)
sol = sol[0]
eta = eta_s.subs(sol)
thv = sp.Matrix([1, 1, 0, 0]) + L*eta
print("     L =", L.tolist())
print("     eta =", list(eta))
Ser = series_E(thv)
check(all(sp.expand(Ser[i].coeff_monomial(X**w)) == 0 for i in range(4) for w in range(i + 1)),
      "after correction x^(i+1) divides E_i o stage identically: F is a polynomial map (also at x=0)")
bpolys = [sp.expand(Ser[i].coeff_monomial(X**(i + 1))).subs({v1: y, v2: z1, v3: z2, v4: z3}, simultaneous=True) for i in range(4)]
print("     boundary polynomials at x=0 (y,z1,z2,z3):", [sp.Poly(b_, y, z1, z2, z3).total_degree() for b_ in bpolys], "total degrees; leading linear parts:",
      [sum(c*vv for c, vv in zip([sp.Poly(b_, y, z1, z2, z3).coeff_monomial(w_) for w_ in (y, z1, z2, z3)], (y, z1, z2, z3))) for b_ in bpolys])
Bm = sp.Matrix(bpolys).jacobian([y, z1, z2, z3])
tri = all(sp.expand(Bm[i, j]) == 0 for i in range(4) for j in range(i + 1, 4))
check(tri and all(sp.expand(Bm[i, i]) != 0 and sp.expand(Bm[i, i]).is_number for i in range(4)),
      "x=0 chart is triangular with constant nonzero diagonal %s: one point over every boundary target" % [Bm[i, i] for i in range(4)])

check(sp.expand(sp.Matrix(Sw).jacobian([gm, t, e, l]).det() - gm) == 0,
      "sweep determinant: det d(S1..S4)/d(gamma,t,e,l) = gamma identically; chain x^10 * det(stage) * gamma^8 * gamma^2 * (gamma x)^(-10) gives det F = det(stage) = det L = 1")
# Jacobian determinant of the full map = 1 at random rational points
gamS, c1S, c2S, c3S = list(thv)
Ev = [E[i].subs({ga: gamS, h: c1S, k: c2S, m: c3S}, simultaneous=True) for i in range(4)]
Fx = [gamS*x] + [Ev[i]/x**(i + 1) for i in range(4)]
Fx = [f_.subs({v1: x*y, v2: x**2*z1, v3: x**3*z2, v4: x**4*z3}, simultaneous=True) for f_ in Fx]
for _ in range(2):
    pt = {x: Q(random.randint(1, 5), random.randint(1, 3)), y: Q(random.randint(-3, 3), 2), z1: Q(random.randint(-3, 3), 2),
          z2: Q(random.randint(-3, 3), 2), z3: Q(random.randint(-3, 3), 2)}
    Mj = sp.Matrix([[sp.diff(f_, w_).subs(pt) for w_ in (x, y, z1, z2, z3)] for f_ in Fx])
    check(Mj.det() == 1, "Jacobian determinant of the degree-13 map equals 1 at a random rational point")

# ---- fibre reduction
tt = sp.symbols("tt")
Y1, Y2, Y3, Y4 = sp.symbols("Y1 Y2 Y3 Y4")
eY = Y3 - 2*Y2*tt + Y1*tt**2
lY = Y4 - 3*Y2*tt**2 + 2*Y1*tt**3
RY = sp.expand(f13.subs(t, tt) + tt*eY + lY + tt*Y1 - Y2)
u_, v_, w_, z_ = sp.symbols("u_ v_ w_ z_")
check(sp.expand(RY - (tt**13 + (3*Y1 - 10)*tt**3 + (9 - 5*Y2)*tt**2 + (Y1 + Y3)*tt + (Y4 - Y2))) == 0,
      "R_Y = t^13 + (3A-10) t^3 + (9-5B) t^2 + (A+K) t + (L0-B), with (A,B,K,L0) = (Y1,Y2,Y3,Y4)")
Gam = sp.expand(Y1 - X1.subs({t: tt, e: eY, l: lY}, simultaneous=True))
check(sp.rem(sp.Poly(sp.expand(Gam - sp.diff(RY, tt)), tt), sp.Poly(RY, tt)).is_zero, "gamma(t) = R_Y'(t) modulo R_Y(t)")
SwY = [sp.expand(Sw[i].subs({t: tt, e: eY, l: lY, gm: Gam}, simultaneous=True) - (Y1, Y2, Y3, Y4)[i]) for i in range(4)]
check(all(sp.rem(sp.Poly(q_, tt), sp.Poly(RY, tt)).is_zero for q_ in SwY), "S(gamma,t,e(t),l(t)) = Y holds modulo R_Y(t)")
# the excess bound: 13 R - t R' has degree <= 3
Rg = tt**13 + u_*tt**3 + v_*tt**2 + w_*tt + z_
Lam = sp.expand(13*Rg - tt*sp.diff(Rg, tt))
check(Lam == 10*u_*tt**3 + 11*v_*tt**2 + 12*w_*tt + 13*z_, "13 R - t R' = 10u t^3 + 11 v t^2 + 12 w t + 13 z  (so deg gcd(R,R') <= 3 unless R = t^13)")

# ---- stage inverse, exact lift
Linv = L.inv()
def stage_inverse(gam, hh, kk, mm):
    et = Linv*sp.Matrix([gam - 1, hh - 1, kk, mm])
    w1_ = et[0]; w2_ = et[1]
    w3_ = et[2] - sol[a1]*w1_**2
    w4_ = et[3] - (sol[b1]*w1_**3 + sol[b2]*w1_**2 + sol[b3]*w1_*w2_)
    return w1_, w2_, w3_, w4_
chk = stage_inverse(*list(thv))
check(all(sp.expand(chk[i] - (v1, v2, v3, v4)[i]) == 0 for i in range(4)), "explicit polynomial inverse of the stage")
Epolys = [sp.Poly(e_, ga, h, k, m) for e_ in E]
def E_eval(i, gv, a_, b_, c_):
    r = Fr(0)
    for mon, co in Epolys[i].terms():
        co = sp.Rational(co)
        r += Fr(int(co.p), int(co.q))*gv**mon[0]*a_**mon[1]*b_**mon[2]*c_**mon[3]
    return r
Lq = [[Fr(int(sp.Rational(L[i, j]).p), int(sp.Rational(L[i, j]).q)) for j in range(4)] for i in range(4)]
ai1, bi1, bi2, bi3 = [int(sol[s_]) for s_ in (a1, b1, b2, b3)]
def stage_eval(vv):
    w1_, w2_, w3_, w4_ = vv
    et = [w1_, w2_, w3_ + ai1*w1_**2, w4_ + bi1*w1_**3 + bi2*w1_**2 + bi3*w1_*w2_]
    th_ = [1 + sum(Lq[0][j]*et[j] for j in range(4)), 1 + sum(Lq[1][j]*et[j] for j in range(4)),
           sum(Lq[2][j]*et[j] for j in range(4)), sum(Lq[3][j]*et[j] for j in range(4))]
    return th_
def F13_eval(src):
    xx, yy, a_, b_, c_ = src
    vv = (xx*yy, xx**2*a_, xx**3*b_, xx**4*c_)
    gam, hh, kk, mm = stage_eval(vv)
    return (gam*xx,) + tuple(E_eval(i, gam, hh, kk, mm)/xx**(i + 1) for i in range(4))
def FQ(v):
    v = Fr(v); return fmpq(v.numerator, v.denominator)
def Rpoly_uvwz(u, v, w, z):
    T = fmpq_poly([0, 1])
    return T**13 + FQ(u)*T**3 + FQ(v)*T**2 + FQ(w)*T + FQ(z)
def uvwz_from_target(c, p_, q_, r_, s_):
    A = c*p_; B = c**2*q_; K = c**3*r_; L0 = c**4*s_
    return (3*A - 10, 9 - 5*B, A + K, L0 - B)
def target_from_uvwz(c, u, v, w, z):
    A = (u + 10)/3; B = (9 - v)/5; K = w - A; L0 = z + B
    return (c, A/c, B/c**2, K/c**3, L0/c**4)
def count_R(P):
    d = P.gcd(P.derivative())
    return P.degree() - 2*d.degree() + (d.gcd(P.derivative().derivative()).degree() if d.degree() > 0 else 0)
def lift_root(c, uvwz, root):
    u, v, w, z = uvwz
    A = (u + 10)/3; B = (9 - v)/5; K = w - A; L0 = z + B
    ev = lambda P_, r_: sum(Fr(int(co.p), int(co.q))*r_**i for i, co in enumerate(P_.coeffs()))
    Rp = Rpoly_uvwz(*uvwz)
    gam = ev(Rp.derivative(), root)
    assert gam != 0
    ee = K - 2*B*root + A*root**2
    ll = L0 - 3*B*root**2 + 2*A*root**3
    xx = c/gam
    vv = stage_inverse(gam, root/gam, ee/gam**3, ll/gam**4)
    vv = tuple(Fr(int(sp.Rational(q_).p), int(sp.Rational(q_).q)) for q_ in vv)
    return (xx, vv[0]/xx, vv[1]/xx**2, vv[2]/xx**3, vv[3]/xx**4)
for _ in range(4):
    r0 = Fr(random.randint(-3, 3), random.randint(1, 2))
    u, v, w = [Fr(random.randint(-5, 5), random.randint(1, 3)) for _ in range(3)]
    z = -(r0**13 + u*r0**3 + v*r0**2 + w*r0)
    c = Fr(random.randint(1, 3), random.randint(1, 2))
    Rp = Rpoly_uvwz(u, v, w, z)
    if sum(Fr(int(co.p), int(co.q))*r0**i for i, co in enumerate(Rp.derivative().coeffs())) == 0:
        continue
    src = lift_root(c, (u, v, w, z), r0)
    check(F13_eval(src) == target_from_uvwz(c, u, v, w, z), "exact lift of a rational simple root: F(source) = target")

# ---- boundary c = 0
E0 = [sp.expand(e_.subs(ga, 0)) for e_ in E]
print("     E_i(gamma=0,u) =", [sp.factor(e_) for e_ in E0])
jj, hq, kq, mq = sp.symbols("jj hq kq mq")
pbd = [jj*E0[0], jj**2*E0[1], jj**3*E0[2], jj**4*E0[3]]
pbd = [e_.subs({h: hq/jj, k: kq/jj**3, m: mq/jj**4}, simultaneous=True) for e_ in pbd]
pbd = [sp.expand(e_) for e_ in pbd]
print("     gamma=0 chart (j=1/x, H=h/x, V=k/x^3, W=m/x^4): p,q,r,s =", [sp.factor(e_) for e_ in pbd])
pp, qq, rr, ss = pbd
D13 = sp.expand(pp**2 + 36*qq)
check(D13 == jj**2 and sp.expand(pp - jj + 18*hq) == 0 and sp.expand(rr - hq**2*jj - kq) == 0 and sp.expand(ss - 9*hq**4 - hq**3*jj - mq) == 0,
      "gamma=0 chart: p=j-18H, r=jH^2+V, s=9H^4+jH^3+W and p^2+36 q = j^2; each nonzero j with j^2 = p^2+36q gives exactly one point")

# ---- sizes: patterns by Hensel certificate (R family has free coefficients (u,v,w,z))
pats = {11: {2: 1}, 10: {3: 1}, 9: {2: 2}, 8: {3: 1, 2: 1}, 7: {2: 3}}
def hensel_certificate(pattern, p, maxtargets=80):
    d = sum((mm_ - 1)*kk_ for mm_, kk_ in pattern.items())
    T = nmod_poly([0, 1], p)
    for tgtv in itertools.product(range(p), repeat=4):
        u, v, w, z = tgtv
        Rm = T**13 + u*T**3 + v*T**2 + w*T + z
        sf = Rm.factor_squarefree()[1]
        cls = {}
        for f_, k_ in sf:
            cls[k_] = cls.get(k_, nmod_poly([1], p))*f_
        shape = {mm_: cls[mm_].degree() for mm_ in cls if mm_ > 1}
        if shape != pattern or any(mm_ >= p for mm_ in cls):
            continue
        mon = lambda f_: f_ * pow(int(f_[f_.degree()]), -1, p)
        Hs_ = {mm_: mon(cls[mm_]) for mm_ in cls}
        cols = []; labels = []
        def co13(poly):
            return [int(poly[i]) % p if i <= poly.degree() else 0 for i in range(13)]
        for mm_, H_ in Hs_.items():
            if mm_ == 1:
                continue
            others = nmod_poly([1], p)
            for m2, H2 in Hs_.items():
                others = others*(H2**m2 if m2 != mm_ else H_**(mm_ - 1))
            for i in range(H_.degree()):
                cols.append(co13(mm_*others*T**i)); labels.append("H%d[%d]" % (mm_, i))
        if 1 in Hs_:
            base = nmod_poly([1], p)
            for mm_, H_ in Hs_.items():
                if mm_ != 1:
                    base = base*H_**mm_
            for i in range(Hs_[1].degree()):
                cols.append(co13(base*T**i)); labels.append("V[%d]" % i)
        for nm, mono in zip("uvwz", (3, 2, 1, 0)):
            cols.append(co13(-(T**mono))); labels.append("target_" + nm)
        N = len(cols)
        assert N == 17 - d, (N, d)
        for drop in itertools.combinations(range(N), N - 13):
            keep = [i for i in range(N) if i not in drop]
            Mm = nmod_mat(13, 13, [cols[j][r] for r in range(13) for j in keep], p)
            if int(Mm.det()) % p != 0:
                return dict(target=tgtv, fixed=[labels[i] for i in drop])
    return None
cert_ok = True
for size, pat in pats.items():
    found = None
    for p in (7, 11, 13, 17):
        found = hensel_certificate(pat, p)
        if found:
            print("       size %2d  %s  p=%d  (u,v,w,z) mod p = %s  fixed %s" % (size, pat, p, found["target"], found["fixed"]))
            break
    cert_ok = cert_ok and found is not None
check(cert_ok, "interior sizes 11,10,9,8,7 are attained at complex targets (multiplicity patterns lift by Hensel)")
# rational witnesses for sizes 13, 11, 10, 9 and 0
def rational_with_pattern(rootmults):
    """R = t^13+u t^3+v t^2+w t+z with prescribed multiplicities at given rational roots: linear in (u,v,w,z);
    surplus coordinates (the first ones) are set to random small rationals"""
    names = sp.symbols("uu vv ww zz")
    ts_ = sp.Symbol("t")
    Rs = ts_**13 + names[0]*ts_**3 + names[1]*ts_**2 + names[2]*ts_ + names[3]
    eqs_ = []
    for r0, mm_ in rootmults:
        for d_ in range(mm_):
            eqs_.append(sp.diff(Rs, ts_, d_).subs(ts_, r0))
    n = len(eqs_)
    if n > 4:
        return None
    free = {names[i_]: sp.Rational(random.randint(-4, 4), random.randint(1, 3)) for i_ in range(4 - n)}
    sl = sp.solve([q_.subs(free) for q_ in eqs_], list(names[4 - n:]), dict=True)
    if not sl:
        return None
    full = dict(free); full.update(sl[0])
    return tuple(Fr(int(sp.Rational(full[s_]).p), int(sp.Rational(full[s_]).q)) for s_ in names)
wits = {13: [], 11: [(1, 2)], 10: [(1, 3)], 9: [(1, 2), (-1, 2)]}
for size, rm in wits.items():
    if rm:
        uvwz = rational_with_pattern(rm)
    else:
        uvwz = (Fr(0), Fr(0), Fr(0), Fr(-1))
    n_ = count_R(Rpoly_uvwz(*uvwz))
    check(n_ == size, "rational witness (u,v,w,z)=%s has exactly %d preimages" % (tuple(map(str, uvwz)), n_))
uvwz = rational_with_pattern([(1, 4)])
check(count_R(Rpoly_uvwz(*uvwz)) == 9, "a quadruple root gives size 9 as well (rational witness)")
check(count_R(Rpoly_uvwz(Fr(0), Fr(0), Fr(0), Fr(0))) == 0, "(u,v,w,z)=0, i.e. (A,B,K,L0)=(10/3,9/5,-10/3,9/5): R = t^13, size 0")

# ---- 200 targets
def rf(lo=-6, hi=6, den=3):
    return Fr(random.randint(lo, hi), random.randint(1, den))
tests = []
for _ in range(70):
    tests.append(target_from_uvwz(Fr(random.randint(1, 3), random.randint(1, 3)), rf(), rf(), rf(), rf()))
for _ in range(110):
    kind = random.choice(["2", "3", "22", "4"])
    rm = {"2": [(rf(-3, 3, 2), 2)], "3": [(rf(-3, 3, 2), 3)], "22": [(rf(-3, 3, 2), 2), (rf(-3, 3, 2), 2)], "4": [(rf(-3, 3, 2), 4)]}[kind]
    if kind == "22" and rm[0][0] == rm[1][0]:
        continue
    if any(r0 == 0 for r0, _ in rm):
        pass
    uvwz = rational_with_pattern([(sp.Rational(r0.numerator, r0.denominator), mm_) for r0, mm_ in rm])
    if uvwz is None:
        continue
    tests.append(target_from_uvwz(Fr(random.randint(1, 3), random.randint(1, 3)), *uvwz))
while len(tests) < 200:
    tests.append((Fr(0), rf(), rf(), rf(), rf()))
sizes = {}
bad = 0
for tg in tests[:200]:
    c = tg[0]
    if c == 0:
        pred = 3 if (tg[1]**2 + 36*tg[2]) != 0 else 1
        sizes[("b", pred)] = sizes.get(("b", pred), 0) + 1
        continue
    uvwz = uvwz_from_target(*tg)
    Rp = Rpoly_uvwz(*uvwz)
    n1 = count_R(Rp)
    ex = sum(sp.Rational(int(co.p), int(co.q))*tt**i for i, co in enumerate(Rp.coeffs()))
    n2 = sum(sp.degree(f_, tt) for f_, mm_ in sp.factor_list(sp.Poly(ex, tt))[1] if mm_ == 1)
    if n1 != n2:
        bad += 1
    sizes[("i", n1)] = sizes.get(("i", n1), 0) + 1
check(bad == 0, "200 rational targets: gcd formula equals the count of simple roots from exact factorisation over Q; sizes met %s" % dict(sorted(sizes.items())))

# ---- brute force over F_p^5
def F13_modp_all(p):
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
    st_ = [eval_all(terms(e_, (v1, v2, v3, v4)), V, p) for e_ in list(thv)]
    xinv = np.array([pow(int(vv), -1, p) if vv else 0 for vv in range(p)], dtype=np.int64)[xg]
    outs = [(st_[0]*xg) % p]
    xi = np.ones_like(xg)
    for i in range(4):
        xi = xi*xinv % p
        Ei_ = eval_all(terms(E[i], (ga, h, k, m)), st_, p)
        outs.append(Ei_*xi % p)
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
        D = (pv*pv + 36*qv) % p
        if D == 0:
            return 1
        return 1 + sum(1 for jj_ in range(1, p) if (jj_*jj_ - D) % p == 0)
    A = c*pv % p; B = c*c*qv % p; K = c**3*rv % p; L0 = c**4*sv % p
    u, v, w, z = (3*A - 10) % p, (9 - 5*B) % p, (A + K) % p, (L0 - B) % p
    cnt = 0
    for r0 in range(p):
        val = (pow(r0, 13, p) + u*r0**3 + v*r0**2 + w*r0 + z) % p
        der = (13*pow(r0, 12, p) + 3*u*r0**2 + 2*v*r0 + w) % p
        if val == 0 and der != 0:
            cnt += 1
    return cnt
for p in (7, 11):
    cnt = F13_modp_all(p)
    mism = 0; hist = {}; idx = 0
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
