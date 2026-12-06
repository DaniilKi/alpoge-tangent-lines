"""Hardening pass: independent rebuild of Theorem A (map F4).  6 December 2026.
Own construction of F4 (python-flint), own symbolic identities (sympy), own implementation of the fibre rule
(factorisation over Q, every simple root lifted to an exact preimage in Q[s]/(factor)), boundary lifts,
brute force over F_5, F_7, F_13 and over the non-prime field F_25.
Prints PASS/FAIL; exits non-zero on failure."""
import sys, time, random
import sympy as sp
import numpy as np
from flint import fmpq, fmpq_poly, fmpz_poly
from hlib import *

random.seed(4061206)
T0 = time.time()
ok = True


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    ok = ok and bool(cond)


# ------------------------------------------------------------------ 1. the map
ctx, F = build_F4()
check([f.total_degree() for f in F] == [4, 11, 12, 21], "F4 component degrees 4,11,12,21 (term counts %s)" % [len(f) for f in F])
check(jacobian_det(ctx, F) == fmpq(-44, 9), "det J(F4) = -44/9 identically (flint, cofactor expansion of the expanded map)")
FT = [mpoly_terms(f) for f in F]

# ------------------------------------------------------------------ 2. sweep identities (sympy, typed again)
s, a, g, Y1, Y2, Y3 = sp.symbols("s a g Y1 Y2 Y3")
R_ = sp.Rational
Av = [s/3 - R_(4, 3)*s**2, R_(2, 3)*s**2 - R_(8, 9)*s**3, 2*s + R_(7, 9)*s**3 - R_(2, 3)*s**4]
Bv = [s**2 - 1, s**3, s**4 + s**2 + 2]
Dv = [1, s, s**2]
S = [Av[i] + a*Bv[i] + g*Dv[i] for i in range(3)]
phi = 2*s - R_(2, 9)*s**3 - R_(2, 9)*s**4
check(sp.expand(S[2] - 2*s*S[1] + s**2*S[0] - (2*a + phi)) == 0, "S3 - 2s S2 + s^2 S1 = 2a + 2s - 2s^3/9 - 2s^4/9 (no gamma)")
a_s = (Y3 - 2*s*Y2 + s**2*Y1 - phi)/2
g_s = sp.expand(Y1 - (Av[0] + a_s*Bv[0]))
Rs = sp.expand((S[1] - Y2).subs({a: a_s, g: g_s}))          # second sweep equation
P = sp.expand(9*Rs)
Acf, Bcf, Dcf = 4 + R_(9, 2)*Y1, -6 - 9*Y2, 9*Y1 + R_(9, 2)*Y3
check(sp.expand(P - (s**5 + s**4 + Acf*s**3 + Bcf*s**2 + Dcf*s + Bcf + 6)) == 0, "9 * (second equation) = P = s^5+s^4+A s^3+B s^2+D s+B+6")
check(sp.expand((S[0] - Y1).subs({a: a_s, g: g_s})) == 0, "first equation holds identically after gamma = Y1 - X1")
check(sp.expand((S[2] - Y3).subs({a: a_s, g: g_s}) - 2*s*Rs) == 0, "third equation = 2s * (second equation) exactly")
check(sp.expand(sp.diff(Rs, s) - g_s - s*Rs) == 0, "R' - gamma = s R (R = P/9): gamma(s0) = R'(s0) at a root")
check(sp.expand(sp.Matrix(S).jacobian([g, s, a]).det()) in (2*g, -2*g), "sweep determinant det dS/d(gamma,s,a) = +-2 gamma: %s"
      % sp.expand(sp.Matrix(S).jacobian([g, s, a]).det()))

# ------------------------------------------------------------------ 3. the rule, own implementation
st = fmpq_poly([0, 1])


def P_poly(Y):
    y1, y2, y3 = Y
    A_, B_, D_ = 4 + fmpq(9, 2)*y1, -6 - 9*y2, 9*y1 + fmpq(9, 2)*y3
    return fmpq_poly([B_ + 6, D_, B_, A_, 1, 1])


def factor_Q(pol):
    """irreducible factors over Q with multiplicities (monic fmpq_poly)"""
    den = pol.denom()
    zp = fmpz_poly([int(c*den) for c in pol.coeffs()])
    _, fl = zp.factor()
    out = []
    for f, e in fl:
        fq = fmpq_poly([fmpq(int(c)) for c in f.coeffs()])
        out.append((fq*(1/fq[fq.degree()]), e))
    return out


def rule_factor(Y):
    return sum(f.degree() for f, e in factor_Q(P_poly(Y)) if e == 1)


def rule_gcd(Y):
    p = P_poly(Y)
    g1 = p.gcd(p.derivative())
    g2 = g1.gcd(p.derivative().derivative())
    return 5 - 2*g1.degree() + g2.degree()


def lift(c, Y, f):
    """the source point attached to the root class s mod f (f irreducible factor of P); coordinates in Q[s]/(f)"""
    y1, y2, y3 = Y
    sv = NFE(f, st)
    ph = 2*sv - fmpq(2, 9)*sv**3 - fmpq(2, 9)*sv**4
    av = (y3 - 2*sv*y2 + sv**2*y1 - ph)/NFE(f, fmpq(2))
    X1 = fmpq(1, 3)*sv - fmpq(4, 3)*sv**2 + av*(sv**2 - 1)
    gv = y1 - X1
    return sv, av, gv


def source_point(c, sv, av, gv):
    x = c/gv
    u1 = sv/gv
    u2 = av/gv
    xz = u1 - 1
    xy = fmpq(9, 22)*(u2 + fmpq(7, 9) - fmpq(8, 3)*xz)
    x2t = gv - 1 - xy
    return [x, xy/x, xz/x, x2t/(x*x)]


def verify_fibre(c, Y):
    """returns (size by rule, all checks ok): every simple root lifts to a preimage, gamma = 0 at multiple roots"""
    tgt = [c, Y[0]/c, Y[1]/c**2, Y[2]/c]
    good = True
    n = 0
    for f, e in factor_Q(P_poly(Y)):
        sv, av, gv = lift(c, Y, f)
        if e == 1:
            pt = source_point(c, sv, av, gv)
            one = NFE(f, fmpq(1))
            vals = [eval_terms(T, pt, one) for T in FT]
            good = good and all(vals[i] == tgt[i] for i in range(4))
            n += f.degree()
        else:
            good = good and gv.is_zero()
    return n, good


def rq(lo=-6, hi=6, den=4):
    return fmpq(random.randint(lo, hi), random.randint(1, den))


def Y_from_ABD(A_, B_, D_):
    y1 = (A_ - 4)*fmpq(2, 9)
    return (y1, -(B_ + 6)/9, (D_ - 9*y1)*fmpq(2, 9))


targets = []
for _ in range(80):
    c = fmpq(random.randint(1, 5), random.randint(1, 3))*random.choice([1, -1])
    targets.append((c, (rq(), rq(), rq())))
for _ in range(40):                      # prescribed rational double root r: P = (s-r)^2 (s^3 + (1+2r) s^2 + al s + be)
    r = rq(-4, 4, 3); al = rq()
    be = sp.symbols("be")
    rr, aa = sp.Rational(int(r.p), int(r.q)), sp.Rational(int(al.p), int(al.q))
    Pp = sp.Poly(sp.expand((s - rr)**2*(s**3 + (1 + 2*rr)*s**2 + aa*s + be)), s)
    sol = sp.solve(Pp.coeff_monomial(1) - Pp.coeff_monomial(s**2) - 6, be)
    if not sol:
        continue
    Pp = sp.Poly(Pp.as_expr().subs(be, sol[0]), s)
    co = [fmpq(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in reversed(Pp.all_coeffs())]
    targets.append((fmpq(random.randint(1, 3)), Y_from_ABD(co[3], co[2], co[1])))
for _ in range(30):                      # prescribed rational triple root
    r = rq(-4, 4, 3)
    be = sp.symbols("be")
    rr = sp.Rational(int(r.p), int(r.q))
    Pp = sp.Poly(sp.expand((s - rr)**3*(s**2 + (1 + 3*rr)*s + be)), s)
    sol = sp.solve(Pp.coeff_monomial(1) - Pp.coeff_monomial(s**2) - 6, be)
    if not sol:
        continue
    Pp = sp.Poly(Pp.as_expr().subs(be, sol[0]), s)
    co = [fmpq(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in reversed(Pp.all_coeffs())]
    targets.append((fmpq(random.randint(1, 3)), Y_from_ABD(co[3], co[2], co[1])))
targets.append((fmpq(1), (fmpq(-13, 6), fmpq(-5, 18), fmpq(97, 18))))      # the five-point target of Machina Mathematica
targets.append((fmpq(1), (fmpq(0), fmpq(0), fmpq(0))))
hist = {}
allgood = True
for c, Y in targets:
    n, good = verify_fibre(c, Y)
    allgood = allgood and good and n == rule_gcd(Y) == rule_factor(Y)
    hist[n] = hist.get(n, 0) + 1
check(allgood, "%d rational targets (c != 0): gcd formula = factorisation count; every simple root, rational or not, lifted in Q[s]/(factor) "
      "to an exact preimage of the expanded F4; gamma = 0 at every multiple root.  Sizes met: %s" % (len(targets), dict(sorted(hist.items()))))
P5 = P_poly((fmpq(-13, 6), fmpq(-5, 18), fmpq(97, 18)))
check(sorted(-f[0] for f, e in factor_Q(P5)) == [fmpq(-5, 2), fmpq(-1), fmpq(-1, 2), fmpq(1), fmpq(2)],
      "target (1,-13/6,-5/18,97/18): P has the five rational roots -5/2,-1,-1/2,1,2 (five rational preimages, verified above)")

# ------------------------------------------------------------------ 4. partitions
rho, r = sp.symbols("rho r")
h = 3*rho**5 + 2*rho**4 + 2*rho**3 - 2*rho**2 - rho + 8


def rel(Pexpr):
    Pp = sp.Poly(sp.expand(Pexpr), s)
    return Pp.coeff_monomial(s**4), sp.expand(Pp.coeff_monomial(1) - Pp.coeff_monomial(s**2) - 6)


c4, rl = rel((s + R_(1, 5))**5)
check(c4 == 1 and rl == R_(-18999, 3125), "(5): P = (s+1/5)^5 has relation defect -18999/3125 != 0: partition (5) does not occur")
c4, rl = rel((s - rho)**3*(s + (1 + 3*rho)/2)**2)
check(c4 == 1 and sp.expand(rl + R_(3, 4)*h) == 0, "(3,2): relation = -(3/4) h(rho)")
check(sp.Poly(h, rho).is_irreducible and sp.discriminant(h, rho) == 1292134656 and h.subs(rho, R_(-1, 5)) != 0,
      "h irreducible over Q, disc h = 1292134656 != 0, h(-1/5) != 0: five empty-fibre curves")
for expr, name in ((s**5 + s**4 + 6, "(1^5)"), (s**2*(s - 1)*(s**2 + 2*s + 6), "(2,1^3)"), ((s + 1)**3*(s**2 - 2*s - R_(1, 2)), "(3,1^2)")):
    c4, rl = rel(expr)
    mult = sorted([e for _, e in sp.factor_list(expr, extension=None)[1]], reverse=True)
    sq = sp.Poly(expr, s)
    gdeg = sp.gcd(sq, sq.diff(s)).degree()
    check(c4 == 1 and rl == 0 and gdeg == {"(1^5)": 0, "(2,1^3)": 1, "(3,1^2)": 2}[name], "witness for %s lies in the family (deg gcd(P,P') = %d)" % (name, gdeg))
c4, rl = rel(s**2*(s - r)**2*(s + 1 + 2*r))
q221 = -2*r**3 - r**2 - 6
check(c4 == 1 and sp.expand(rl - q221) == 0 and all(sp.resultant(q221, lo, r) != 0 for lo in (r, 3*r + 1, 2*r + 1)),
      "(2,2,1): P = s^2 (s-r)^2 (s+1+2r), relation -2r^3-r^2-6 = 0, coprime to r, 3r+1, 2r+1")
c4, rl = rel((s - r)**4*(s + 1 + 4*r))
q41 = 4*r**5 + r**4 - 20*r**3 - 6*r**2 - 6
check(c4 == 1 and sp.expand(rl - q41) == 0 and sp.resultant(q41, 5*r + 1, r) != 0, "(4,1): P = (s-r)^4 (s+1+4r), relation 4r^5+r^4-20r^3-6r^2-6 = 0, coprime to 5r+1")


def algebraic_target_check(relpoly, Pexpr, simple_root_expr, name, expect):
    """work in K = Q[r]/(irreducible factor of relpoly): target has coordinates in K; lift the simple root (if any) and test gamma at multiple roots"""
    res = True
    for fac, _ in sp.factor_list(relpoly)[1]:
        fp = sp.Poly(fac, r)
        phi_ = fmpq_poly([fmpq(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in reversed(fp.all_coeffs())])
        rv = NFE(phi_, fmpq_poly([0, 1]))
        one = NFE(phi_, fmpq(1))
        Pp = sp.Poly(sp.expand(Pexpr), s)

        def ev(e_):
            pe = sp.Poly(e_, r)
            acc = one - one
            for cf in pe.all_coeffs():
                acc = acc*rv + fmpq(int(sp.Rational(cf).p), int(sp.Rational(cf).q))
            return acc
        A_, B_, D_ = [ev(Pp.coeff_monomial(s**k)) for k in (3, 2, 1)]
        y1 = (A_ - 4)*fmpq(2, 9); y2 = (B_ + 6)*fmpq(-1, 9); y3 = (D_ - 9*y1)*fmpq(2, 9)

        def lift_at(sv):
            ph = 2*sv - fmpq(2, 9)*sv**3 - fmpq(2, 9)*sv**4
            av = (y3 - 2*sv*y2 + sv**2*y1 - ph)*fmpq(1, 2)
            gv = y1 - (fmpq(1, 3)*sv - fmpq(4, 3)*sv**2 + av*(sv**2 - 1))
            return av, gv
        n = 0
        for root_expr, mult in simple_root_expr:
            sv = ev(root_expr)
            av, gv = lift_at(sv)
            if mult == 1:
                pt = source_point(one, sv, av, gv)
                vals = [eval_terms(T, pt, one) for T in FT]
                res = res and vals[0] == one and vals[1] == y1 and vals[2] == y2 and vals[3] == y3
                n += 1
            else:
                res = res and gv.is_zero()
        res = res and n == expect
    check(res, "%s over Q[r]/(factor): fibre size %d (simple roots lifted exactly; gamma = 0 at the multiple roots)" % (name, expect))


algebraic_target_check(q221, s**2*(s - r)**2*(s + 1 + 2*r), [(sp.Integer(0)*r, 2), (r, 2), (-1 - 2*r, 1)], "(2,2,1)", 1)
algebraic_target_check(q41, (s - r)**4*(s + 1 + 4*r), [(r, 4), (-1 - 4*r, 1)], "(4,1)", 1)
algebraic_target_check(h.subs(rho, r), (s - r)**3*(s + (1 + 3*r)/2)**2, [(r, 3), (-(1 + 3*r)/2, 2)], "(3,2)", 0)

# ------------------------------------------------------------------ 5. boundary
x_, y_, z_, t_ = ctx.gens()
bx = [mpoly_terms(f) for f in F]
x0 = [[(m, c) for m, c in T if m[0] == 0] for T in bx]
exp_v2 = {(0, 1, 0, 0): fmpq(-26, 9), (0, 0, 1, 0): fmpq(-35, 9)}
exp_v3 = {(0, 2, 0, 0): fmpq(37, 9), (0, 1, 1, 0): fmpq(16, 3), (0, 0, 2, 0): fmpq(11, 3), (0, 0, 0, 1): fmpq(-22, 9)}
exp_v4 = {(0, 1, 0, 0): fmpq(20, 3), (0, 0, 1, 0): fmpq(29, 3)}
check(x0[0] == [] and dict(x0[1]) == exp_v2 and dict(x0[2]) == exp_v3 and dict(x0[3]) == exp_v4
      and fmpq(-26, 9)*fmpq(29, 3) - fmpq(-35, 9)*fmpq(20, 3) == -2,
      "x=0 chart: v2=-26y/9-35z/9, v3=37y^2/9+16yz/3+11z^2/3-22t/9, v4=20y/3+29z/3; det of (y,z)->(v2,v4) is -2: bijection onto c=0")
u1, u2, j, hh = sp.symbols("u1 u2 j hh")
E = [sp.cancel(sp.expand(S[i].subs({s: g*u1, a: g*u2}, simultaneous=True))/g**e) for i, e in enumerate((1, 2, 1))]
check(all(sp.denom(sp.together(e_)).is_number for e_ in E), "E_i = S_i(gamma, gamma u1, gamma u2)/gamma^{e_i} are polynomials, e = (1,2,1)")
E0 = [sp.expand(e_.subs(g, 0)) for e_ in E]
check(sp.expand(E0[0] - (u1 - 3*u2 + 3)/3) == 0 and sp.expand(E0[1] - u1*(2*u1 + 3)/3) == 0 and sp.expand(E0[2] - 2*(u1 + u2)) == 0,
      "gamma=0 chart: (v2,v3,v4) = (j(u1-3u2+3)/3, j^2 u1(2u1+3)/3, 2j(u1+u2)), j = 1/x")
v2e, v3e, v4e = j*E0[0], j**2*E0[1], j*E0[2]
Lc = v2e + v4e/2
check(sp.expand(Lc - (j + R_(4, 3)*j*u1)) == 0 and sp.expand(Lc**2 - R_(8, 3)*v3e - j**2) == 0, "L = v2+v4/2 = j + 4h/3 (h = j u1) and L^2 - 8 v3/3 = j^2")


def boundary_points(v2, v3, v4):
    """explicit preimages with x != 0 over (0,v2,v3,v4), in Q[j]/(j^2-Delta) or over Q; returns (#points, ok)"""
    L_ = v2 + v4/2
    Dl = L_*L_ - fmpq(8, 3)*v3
    if Dl == 0:
        return 0, True
    num, den = int(Dl.p), int(Dl.q)
    sq = sp.sqrt(sp.Rational(num, den))
    if sq.is_Rational:
        jl = [fmpq(int(sq.p), int(sq.q)), -fmpq(int(sq.p), int(sq.q))]
        fields = [(None, jv) for jv in jl]
    else:
        phi_ = fmpq_poly([-Dl, 0, 1])
        fields = [(phi_, NFE(phi_, fmpq_poly([0, 1])))]
    good = True
    n = 0
    for phi_, jv in fields:
        one = fmpq(1) if phi_ is None else NFE(phi_, fmpq(1))
        hv = (L_ - jv)*fmpq(3, 4)
        u1v = hv/jv
        u2v = (one*v4)/(2*jv) - u1v
        xv = one/jv
        # stage inverse at gamma = 0
        xz = u1v - 1
        xy = fmpq(9, 22)*(u2v + fmpq(7, 9) - fmpq(8, 3)*xz)
        x2t = 0 - 1 - xy
        pt = [xv, xy/xv, xz/xv, x2t/(xv*xv)]
        vals = [eval_terms(T, pt, one) for T in FT]
        good = good and vals[0] == 0*one and vals[1] == one*v2 and vals[2] == one*v3 and vals[3] == one*v4
        n += 1 if phi_ is None else 2
    return n, good


bh = {}
bgood = True
for i in range(60):
    v2, v3, v4 = rq(), rq(), rq()
    if i % 3 == 0:
        v3 = (v2 + v4/2)**2*fmpq(3, 8)          # Delta = 0
    if i % 3 == 1:
        jj = rq(1, 5, 3)
        v3 = ((v2 + v4/2)**2 - jj*jj)*fmpq(3, 8)  # Delta a rational square
    n, good = boundary_points(v2, v3, v4)
    bgood = bgood and good
    # the x = 0 point
    yv = (fmpq(29, 3)*v2 + fmpq(35, 9)*v4)/(-2)
    zv = (fmpq(-26, 9)*v4 - fmpq(20, 3)*v2)/(-2)
    tv = (fmpq(37, 9)*yv*yv + fmpq(16, 3)*yv*zv + fmpq(11, 3)*zv*zv - v3)*fmpq(9, 22)
    vals = [eval_terms(T, [fmpq(0), yv, zv, tv], fmpq(1)) for T in FT]
    bgood = bgood and vals == [0, v2, v3, v4]
    bh[1 + n] = bh.get(1 + n, 0) + 1
check(bgood and set(bh) == {1, 3}, "60 rational boundary targets: explicit preimages (x=0 point and the two points with j^2 = Delta, "
      "also for non-square Delta in Q[j]/(j^2-Delta)) verified on the expanded map; sizes met %s" % dict(sorted(bh.items())))


# ------------------------------------------------------------------ 6. brute force over finite fields, including F_25
def predict_all(K):
    """rule over the finite field K for all q^4 targets: c != 0: number of simple roots of P in K; c = 0: 1 + #{j != 0: j^2 = Delta}"""
    q = K.q
    ax = np.arange(q, dtype=np.int64)
    c, v2, v3, v4 = [g_.reshape(-1) for g_ in np.meshgrid(ax, ax, ax, ax, indexing="ij")]
    mul, add, neg = K.mul, K.add, K.neg
    cst = lambda a_, b_=1: np.full_like(c, K.from_fmpq(fmpq(a_, b_)))
    y1 = mul[c, v2]; y2 = mul[mul[c, c], v3]; y3 = mul[c, v4]
    A_ = add[cst(4), mul[cst(9, 2), y1]]
    B_ = add[cst(-6), mul[cst(-9), y2]]
    D_ = add[mul[cst(9), y1], mul[cst(9, 2), y3]]
    B6 = add[B_, cst(6)]
    pred = np.zeros_like(c)
    for s0 in range(q):
        sv = np.full_like(c, s0)
        # P(s) Horner: ((((s+1)s + A)s + B)s + D)s + B+6
        val = add[sv, cst(1)]
        for co in (A_, B_, D_, B6):
            val = add[mul[val, sv], co]
        # P'(s) = 5s^4+4s^3+3A s^2+2B s+D
        dv = add[mul[cst(5), sv], cst(4)]
        for co in (mul[cst(3), A_], mul[cst(2), B_], D_):
            dv = add[mul[dv, sv], co]
        pred += ((val == 0) & (dv != 0)).astype(np.int64)
    # boundary
    L_ = add[v2, mul[cst(1, 2), v4]]
    Dl = add[mul[L_, L_], mul[cst(-8, 3), v3]]
    nsq = np.zeros(q, dtype=np.int64)
    for jv in range(1, q):
        nsq[K.mul[jv, jv]] += 1
    bpred = 1 + nsq[Dl]
    return np.where(c == 0, bpred, pred)


for p, k in ((5, 1), (7, 1), (13, 1), (5, 2)):
    K = Fq(p, k)
    cnt = K.fibre_counts(FT, 4)
    pred = predict_all(K)
    check(np.array_equal(cnt, pred) and cnt.sum() == K.q**4,
          "F_%d: brute-force fibre sizes of the expanded F4 over all %d targets equal the rule (simple roots in the field; boundary 1+#sqrt): sizes met %s"
          % (K.q, K.q**4, sorted(set(int(v) for v in np.unique(cnt)))))

print("elapsed %.1fs" % (time.time() - T0))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
