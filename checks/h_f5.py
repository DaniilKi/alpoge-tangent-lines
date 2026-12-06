"""Hardening pass: independent rebuild of Lemma 4.1 and Theorem B (map F5), and the new identity
    -120 R'(t) = H (H^2 + 480 t K + 57600 t^2 U),   g'^2 = H^2 + 480 t K + 57600 t^2 U on the fibre,
which gives the simplified rule  N = #{simple roots of R} + 2 #{t : H = K = 0, t U != 0}.
Own construction of F5 (python-flint), own rule implementation, exact lifts in Q[t]/(factor), saturated Groebner
counts at the algebraic targets, boundary lifts, brute force over F_7, F_11, F_13 and the non-prime field F_49.
Prints PASS/FAIL; exits non-zero on failure.   6 December 2026."""
import sys, time, random
import sympy as sp
import numpy as np
from flint import fmpq, fmpq_poly, fmpz_poly
from hlib import *

random.seed(5061206)
T0 = time.time()
ok = True
BIG = "--no-f49" not in sys.argv


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    sys.stdout.flush()
    ok = ok and bool(cond)


R_ = sp.Rational
ctx, F = build_F5()
check([f.total_degree() for f in F] == [3, 12, 14, 16] and jacobian_det(ctx, F) == fmpq(160, 29),
      "F5: degrees 3,12,14,16, det J = 160/29 identically (flint; term counts %s)" % [len(f) for f in F])
FT = [mpoly_terms(f) for f in F]

# ------------------------------------------------------------------ Lemma 4.1 (typed again)
w1, w2, gam = sp.symbols("w1 w2 gam")
X1 = (160*w1**3 - 60*w1**2 - 240*w1*w2 + 51*w1 + 60*w2)/29
X2 = (60*w1**4 - 20*w1**3 - 120*w2**2 + 51*w2)/29
X3 = (-48*w1**5 + 15*w1**4 + 240*w1**3*w2 - 17*w1**3 - 60*w1**2*w2 - 240*w1*w2**2 + 51*w1*w2 + 30*w2**2)/29
Ssw = [X1 + gam, X2 + gam*w1, X3 + gam*w2]
t, b, gp, u, A, B, C = sp.symbols("t b gp u A B C")
Ystar = (R_(23, 58), R_(1709, 9280), R_(1409, 37120))
tr = {w1: t + R_(1, 4), w2: b + R_(17, 80) + t/4, gam: gp/29}
d = [29*(Ssw[i].subs(tr, simultaneous=True) - Ystar[i]) for i in range(3)]
eqA = sp.expand(d[0]); eqB = sp.expand(d[1] - d[0]/4); eqC = sp.expand(d[2] - d[1]/4 - R_(3, 20)*d[0])
check(sp.expand(eqA - (gp + 160*t**3 - 240*b*t)) == 0 and sp.expand(eqB - (gp*t + 60*t**4 - 120*b**2)) == 0
      and sp.expand(eqC - (gp*b - 240*b**2*t + 240*b*t**3 - 48*t**5)) == 0, "Lemma 4.1: translated sweep equations A, B, C")
check(sp.expand(sp.Matrix([eqA, eqB, eqC]).jacobian([gp, t, b]).det() - gp**2) == 0, "Lemma 4.1: Jacobian in (g',t,b) is g'^2")
check(sp.expand(sp.Matrix(Ssw).jacobian([gam, w1, w2]).det() - gam**2) == 0, "original sweep: det dS/d(gamma,w1,w2) = gamma^2 (Gao's table: det J(F0) = gamma^3)")
H = A + 80*t**3; K = C - 32*t**5 - A*t**2; U = (20*t**4 + A*t - B)/120
sb = {b: u + t**2, gp: H + 240*t*u}
check(sp.expand(eqA.subs(sb) - A) == 0 and sp.expand(eqB.subs(sb) - B + 120*(u**2 - U)) == 0 and sp.expand(eqC.subs(sb) - C - (H*u - K)) == 0,
      "Lemma 4.1: with b = u+t^2, g' = H+240tu:  A-eq identically, B-eq = -120(u^2-U), C-eq = Hu-K")
R = sp.expand(K**2 - H**2*U)
check(sp.Poly(R, t).degree() == 10 and sp.Poly(R, t).LC() == R_(-128, 3), "R = K^2 - H^2 U: degree 10, leading coefficient -128/3")

# ------------------------------------------------------------------ new identities
M = sp.expand(H**2 + 480*t*K + 57600*t**2*U)
W = sp.expand(H**2 + 240*t*K)
check(sp.expand(-120*sp.diff(R, t) - H*M) == 0, "NEW: -120 R'(t) = H (H^2 + 480 t K + 57600 t^2 U) identically in Q[A,B,C,t]")
check(sp.expand((H + 240*t*u)**2 - M - 480*t*(H*u - K) - 57600*t**2*(u**2 - U)) == 0,
      "NEW: (H+240tu)^2 = M + 480 t (Hu-K) + 57600 t^2 (u^2-U): g'^2 = M on the fibre")
check(sp.expand(W**2 - 57600*t**2*R + 120*H*sp.diff(R, t)) == 0, "NEW: (H^2+240tK)^2 = 57600 t^2 R - 120 H R'")

# ------------------------------------------------------------------ the two rules, own implementation (fmpq_poly)
tp = fmpq_poly([0, 1])


def HKU(Av, Bv, Cv):
    Hp = Av + 80*tp**3
    Kp = Cv - 32*tp**5 - Av*tp**2
    U120 = 20*tp**4 + Av*tp - Bv
    return Hp, Kp, U120


def factor_Q(pol):
    den = pol.denom()
    zp = fmpz_poly([int(c*den) for c in pol.coeffs()])
    _, fl = zp.factor()
    out = []
    for f, e in fl:
        fq = fmpq_poly([fmpq(int(c)) for c in f.coeffs()])
        out.append((fq*(1/fq[fq.degree()]), e))
    return out


def nroots(pol):
    """number of distinct complex roots"""
    if pol.degree() < 1:
        return 0
    return pol.degree() - pol.gcd(pol.derivative()).degree()


def rule_new(Av, Bv, Cv):
    Hp, Kp, U120 = HKU(Av, Bv, Cv)
    R120 = 120*Kp*Kp - Hp*Hp*U120
    simple = sum(f.degree() for f, e in factor_Q(R120) if e == 1)
    G = Hp.gcd(Kp)
    two = nroots(G) - nroots(G.gcd(tp*U120)) if G.degree() > 0 else 0
    return simple + 2*two


def rule_paper(Av, Bv, Cv):
    Hp, Kp, U120 = HKU(Av, Bv, Cv)
    R120 = 120*Kp*Kp - Hp*Hp*U120
    Wp = Hp*Hp + 240*tp*Kp
    first = nroots(R120) - nroots(R120.gcd(Hp*Wp))
    G = Hp.gcd(Kp)
    two = nroots(G) - nroots(G.gcd(tp*U120)) if G.degree() > 0 else 0
    return first + 2*two


Yst = (fmpq(23, 58), fmpq(1709, 9280), fmpq(1409, 37120))


def ABC_of_target(c, v2, v3, v4):
    Y = (c*v2, c*c*v3, c**3*v4)
    d1, d2, d3 = [29*(Y[i] - Yst[i]) for i in range(3)]
    return d1, d2 - d1/4, d3 - d2/4 - fmpq(3, 20)*d1


def target_of_ABC(Av, Bv, Cv, c=fmpq(1)):
    d1 = Av; d2 = Bv + Av/4; d3 = Cv + d2/4 + fmpq(3, 20)*Av
    Y = [Yst[i] + [d1, d2, d3][i]/29 for i in range(3)]
    return (c, Y[0]/c, Y[1]/c**2, Y[2]/c**3)


def source_from(c, tv, uv, one):
    """(t,u) on the fibre with g' != 0 -> source point (x,y,z,t_src); works in any field containing the coordinates"""
    Av, Bv, Cv = source_from.ABC
    Hv = Av + 80*tv**3
    bv = uv + tv*tv
    gpv = Hv + 240*tv*uv
    gamv = gpv*fmpq(1, 29)
    W1 = tv + fmpq(1, 4)
    W2 = bv + fmpq(17, 80) + tv*fmpq(1, 4)
    x = (one*c)/gamv
    U1 = W1/gamv
    U2 = W2/(gamv*gamv)
    v1 = (gamv - 1)*fmpq(29, 20)
    v2 = (U1 - 1 + fmpq(49, 29)*v1)*fmpq(1, 8)
    v3 = U2 - 1 + fmpq(69, 29)*v1 - 9*v2 - fmpq(4197, 1682)*v1*v1
    return [x, v1/x, v2/(x*x), v3/(x*x*x)]


def verify_fibre(c, Av, Bv, Cv):
    """lift every point predicted by the new rule to an exact preimage of the expanded F5; returns (#points lifted, ok)"""
    tgt = target_of_ABC(Av, Bv, Cv, c)
    source_from.ABC = (Av, Bv, Cv)
    Hp, Kp, U120 = HKU(Av, Bv, Cv)
    R120 = 120*Kp*Kp - Hp*Hp*U120
    n = 0
    good = True
    for f, e in factor_Q(R120):
        if e != 1:
            continue
        one = NFE(f, fmpq(1))
        tv = NFE(f, tp)
        Hv = Av + 80*tv**3
        Kv = Cv - 32*tv**5 - Av*tv*tv
        uv = Kv/Hv
        pt = source_from(c, tv, uv, one)
        vals = [eval_terms(T, pt, one) for T in FT]
        good = good and all(vals[i] == tgt[i] for i in range(4))
        n += f.degree()
    G = Hp.gcd(Kp)
    if G.degree() > 0:
        for f, e in factor_Q(G):
            if (tp*U120) % f == 0 or f.gcd(tp*U120).degree() > 0:
                continue
            assert f.degree() == 1, "non-rational H=K=0 root: not handled by this lifter"
            t0 = -f[0]
            U0 = (20*t0**4 + Av*t0 - Bv)/120
            sq = sp.sqrt(sp.Rational(int(U0.p), int(U0.q)))
            if sq.is_Rational:
                for sg in (1, -1):
                    pt = source_from(c, t0, sg*fmpq(int(sq.p), int(sq.q)), fmpq(1))
                    vals = [eval_terms(T, pt, fmpq(1)) for T in FT]
                    good = good and all(vals[i] == tgt[i] for i in range(4))
            else:
                phi_ = fmpq_poly([-U0, 0, 1])
                one = NFE(phi_, fmpq(1))
                pt = source_from(c, one*t0, NFE(phi_, fmpq_poly([0, 1])), one)
                vals = [eval_terms(T, pt, one) for T in FT]
                good = good and all(vals[i] == tgt[i] for i in range(4))
            n += 2
    return n, good


def rq(lo=-9, hi=9, den=4):
    return fmpq(random.randint(lo, hi), random.randint(1, den))


tests = []
for _ in range(70):
    tests.append((rq(1, 4, 3), rq(), rq(), rq()))
for _ in range(70):                 # critical image, rational z, weighted scaling
    zv = rq(-6, 6, 3); lam = rq(1, 4, 3)*random.choice([1, -1])
    tests.append((rq(1, 3, 2), 80*(2 - 3*zv)*lam**3, 60*(1 - 2*zv*zv)*lam**4, -48*(1 - 5*zv + 5*zv*zv)*lam**5))
for _ in range(8):
    lam = rq(1, 3, 2)
    tests.append((fmpq(1), fmpq(0), -120*lam**4, fmpq(0)))
tests += [(fmpq(1), fmpq(0), fmpq(0), fmpq(0)), (fmpq(2), fmpq(0), fmpq(0), fmpq(0)), (fmpq(1), fmpq(-80), fmpq(-180), fmpq(-48)),
          (fmpq(1), fmpq(-80), fmpq(-60), fmpq(-48)), (fmpq(1), fmpq(0), fmpq(-60), fmpq(-48))]
for _ in range(12):                 # targets with a forced H = K = 0 point: choose t0, then A = -80 t0^3, C = 32 t0^5 + A t0^2
    t0 = rq(-3, 3, 2)
    if t0 == 0:
        continue
    Av = -80*t0**3
    tests.append((fmpq(1), Av, rq(), 32*t0**5 + Av*t0*t0))
hist = {}
good_all = True
for c, Av, Bv, Cv in tests:
    n1, n2 = rule_paper(Av, Bv, Cv), rule_new(Av, Bv, Cv)
    n3, good = verify_fibre(c, Av, Bv, Cv)
    good_all = good_all and good and n1 == n2 == n3
    if not (good and n1 == n2 == n3):
        print("     MISMATCH", (c, Av, Bv, Cv), n1, n2, n3, good)
    hist[n2] = hist.get(n2, 0) + 1
check(good_all, "%d rational targets (c != 0): rule of Theorem B(1) = simplified rule; every predicted point lifted to an exact preimage of the "
      "expanded F5 (in Q[t]/(factor), or Q(sqrt U) at H=K=0).  Sizes met: %s" % (len(tests), dict(sorted(hist.items()))))
check(set(hist) == {0, 4, 7, 10}, "sizes met in the sample are exactly 0, 4, 7, 10")
check(rule_new(fmpq(-80), fmpq(-180), fmpq(-48)) == 10 and nroots(120*HKU(fmpq(-80), fmpq(-180), fmpq(-48))[1]**2
      - HKU(fmpq(-80), fmpq(-180), fmpq(-48))[0]**2*HKU(fmpq(-80), fmpq(-180), fmpq(-48))[2]) == 9,
      "(A,B,C) = (-80,-180,-48): 9 distinct roots of R, 8 simple, one double root with H=K=0 carrying two points: size 10")

# ------------------------------------------------------------------ critical family and the table of Theorem B(2)
z = sp.symbols("z")
Tz = {A: 80*(2 - 3*z), B: 60*(1 - 2*z**2), C: -48*(1 - 5*z + 5*z**2)}
crit = [sp.expand(e_.subs({gp: 0, t: 1, b: z})) for e_ in (eqA, eqB, eqC)]
check(all(sp.expand(crit[i] - Tz[v]) == 0 for i, v in enumerate((A, B, C))), "T(z) is the image of (g',t,b) = (0,1,z)")
check([sp.expand(e_.subs({gp: 0, t: 0, b: 1})) for e_ in (eqA, eqB, eqC)] == [0, -120, 0], "image of (0,0,1) is (0,-120,0)")
lam = sp.symbols("lam")
check(all(sp.expand(e_.subs({gp: lam**3*gp, t: lam*t, b: lam**2*b}, simultaneous=True) - lam**k*e_) == 0 for e_, k in ((eqA, 3), (eqB, 4), (eqC, 5))),
      "weighted homogeneity: weights (3,1,2) on (g',t,b), (3,4,5) on (A,B,C)")
Rz = sp.Poly(sp.expand(R.subs(Tz)), t)
qz, rem = sp.div(Rz, sp.Poly((t - 1)**3, t))
Qz = sp.Poly(sp.expand(R_(-3, 128)*qz.as_expr()), t)
check(rem.is_zero and Qz.LC() == 1 and Qz.degree() == 7 and sp.expand(Qz.as_expr().subs(t, 1) + 900*(z - 1)**3) == 0,
      "along T(z): (t-1)^3 | R, Q = -3R/(128 (t-1)^3) monic of degree 7, Q(1) = -900 (z-1)^3")
p3 = 125*z**3 - 243*z**2 + 156*z - 33
p4 = 480*z**4 - 480*z**3 - 429*z**2 + 648*z - 194
dQ = sp.factor_list(sp.discriminant(Qz.as_expr(), t))          # sympy discriminant (the paper agent used flint)
fl = sorted([(sp.Poly(f, z).monic().as_expr(), e) for f, e in dQ[1]], key=lambda fe: sp.degree(fe[0], z))
want = sorted([(z - 1, 6), (sp.Poly(p3, z).monic().as_expr(), 2), (sp.Poly(p4, z).monic().as_expr(), 2)], key=lambda fe: sp.degree(fe[0], z))
check(dQ[0] != 0 and all(sp.expand(a_[0] - b_[0]) == 0 and a_[1] == b_[1] for a_, b_ in zip(fl, want)) and len(fl) == 3,
      "disc_t Q = kappa (z-1)^6 p3^2 p4^2 with kappa = %s (sympy)" % dQ[0])
check(sp.Poly(p3, z).is_irreducible and sp.Poly(p4, z).is_irreducible, "p3, p4 irreducible over Q")


def std_count(lead, nvars, cap=200):
    seen = set(); frontier = [tuple([0]*nvars)]; res = 0
    while frontier:
        nxt = []
        for mon in frontier:
            if mon in seen:
                continue
            seen.add(mon)
            if any(all(mon[i] >= l[i] for i in range(nvars)) for l in lead):
                continue
            res += 1
            if res > cap:
                return None
            for i in range(nvars):
                m2 = list(mon); m2[i] += 1
                nxt.append(tuple(m2))
        frontier = nxt
    return res


def gb_points(zpoly):
    """number of points (z,t,u) over Q-bar with zpoly(z)=0, u^2=U, Hu=K, g' != 0 on the critical family; these points are reduced"""
    wv = sp.symbols("wv")
    Hs, Ks, Us = [e_.subs(Tz) for e_ in (H, K, U)]
    eqs = [zpoly, sp.expand(120*(u**2 - Us)), sp.expand(Hs*u - Ks), sp.expand(wv*(Hs + 240*t*u) - 1)]
    GBs = sp.groebner(eqs, wv, u, t, z, order="grevlex")
    lead = [sp.Poly(f, wv, u, t, z).monoms(order="grevlex")[0] for f in GBs.exprs]
    return std_count(lead, 4)


g1, g3, g4, g0 = gb_points(z - 1), gb_points(p3), gb_points(p4), gb_points(z - 2)
check((g1, g3, g4, g0) == (4, 21, 16, 7), "saturated Groebner counts on the critical family: z=1: %d (=4), p3(z)=0: %d (=3*7), p4(z)=0: %d (=4*4), z=2: %d (=7)" % (g1, g3, g4, g0))
check(all(rule_new(80*(2 - 3*zv), 60*(1 - 2*zv*zv), -48*(1 - 5*zv + 5*zv*zv)) == 7 for zv in [fmpq(n, dn) for n in range(-12, 13) for dn in (1, 2, 3, 5)] if zv != 1),
      "rule gives 7 at T(z) for 87 rational z != 1")
check(rule_new(fmpq(-80), fmpq(-60), fmpq(-48)) == 4 and rule_new(fmpq(0), fmpq(-120), fmpq(0)) == 4 and rule_new(fmpq(0), fmpq(0), fmpq(0)) == 0,
      "T(1) = (-80,-60,-48): 4;  (0,-120,0): 4;  origin: 0")

# ------------------------------------------------------------------ boundary
x0 = [dict((m, c) for m, c in T if m[0] == 0) for T in FT]
check(x0[0] == {} and x0[1] == {(0, 1, 0, 0): fmpq(1)} and x0[2] == {(0, 0, 1, 0): fmpq(-1), (0, 2, 0, 0): fmpq(-1437, 1682)}
      and x0[3].get((0, 0, 0, 1)) == fmpq(-160, 29) and all(m[3] == 0 for m in x0[3] if m != (0, 0, 0, 1)),
      "x=0 chart: v2 = y, v3 = -z - 1437 y^2/1682, v4 = -160 t/29 + poly(y,z): triangular bijection onto c=0 (v4 = %s)" %
      " + ".join("%s*y^%d z^%d t^%d" % (c, m[1], m[2], m[3]) for m, c in x0[3].items()))
uu1, uu2, j, hh, kk = sp.symbols("uu1 uu2 j hh kk")
E = [sp.cancel(sp.expand(Ssw[i].subs({w1: gam*uu1, w2: gam**2*uu2}, simultaneous=True))/gam**(i + 1)) for i in range(3)]
E0 = [sp.expand(e_.subs(gam, 0)) for e_ in E]
m_ = R_(51, 29)
vv = [sp.expand((j**(i + 1)*E0[i]).subs({uu1: hh/j, uu2: kk/j**2})) for i in range(3)]
check(all(sp.denom(sp.together(e_)).is_number for e_ in E) and sp.expand(vv[0] - (j + m_*hh)) == 0 and sp.expand(vv[1] - (j*hh + m_*kk)) == 0
      and sp.expand(vv[2] - (-m_*hh**3/3 + (j + m_*hh)*kk)) == 0 and sp.expand(vv[0]**3 - 3*m_*vv[0]*vv[1] + 3*m_**2*vv[2] - j**3) == 0,
      "gamma=0 chart: v2 = j+mh, v3 = jh+mk, v4 = -m h^3/3 + v2 k (m = 51/29), and v2^3 - 3m v2 v3 + 3m^2 v4 = j^3")
mq = fmpq(51, 29)
bh = {}
bgood = True
for i in range(45):
    v2, v3, v4 = rq(), rq(), rq()
    if i % 3 == 0:
        v4 = (3*mq*v2*v3 - v2**3)/(3*mq*mq)                    # Theta = 0
    if i % 3 == 1:
        jj = rq(1, 4, 3)
        v4 = (jj**3 + 3*mq*v2*v3 - v2**3)/(3*mq*mq)            # Theta a rational cube
    Th = v2**3 - 3*mq*v2*v3 + 3*mq*mq*v4
    n = 1
    # x = 0 point
    yv = v2; zv = -v3 - fmpq(1437, 1682)*yv*yv
    rest = sum(c*yv**m[1]*zv**m[2] for m, c in x0[3].items() if m != (0, 0, 0, 1))
    tv = (v4 - rest)/fmpq(-160, 29)
    bgood = bgood and [eval_terms(T, [fmpq(0), yv, zv, tv], fmpq(1)) for T in FT] == [0, v2, v3, v4]
    if Th != 0:
        fl = factor_Q(fmpq_poly([-Th, 0, 0, 1]))
        for f, e in fl:
            one = NFE(f, fmpq(1)); jv = NFE(f, tp)
            hv = (v2 - jv)/mq
            kv = (v3 - jv*hv)/mq
            xv = one/jv
            U1 = hv/jv; U2 = kv/(jv*jv)                         # gamma = 0
            v1s = (0 - 1)*fmpq(29, 20)*one
            v2s = (U1 - 1 + fmpq(49, 29)*v1s)*fmpq(1, 8)
            v3s = U2 - 1 + fmpq(69, 29)*v1s - 9*v2s - fmpq(4197, 1682)*v1s*v1s
            pt = [xv, v1s/xv, v2s/(xv*xv), v3s/(xv*xv*xv)]
            vals = [eval_terms(T, pt, one) for T in FT]
            bgood = bgood and vals[0] == 0*one and vals[1] == one*v2 and vals[2] == one*v3 and vals[3] == one*v4
            n += f.degree()
    bh[n] = bh.get(n, 0) + 1
check(bgood and set(bh) == {1, 4}, "45 rational boundary targets: x=0 point and the three points with j^3 = Theta lifted exactly "
      "(in Q[j]/(factor of j^3-Theta)); sizes met %s" % dict(sorted(bh.items())))


# ------------------------------------------------------------------ brute force over finite fields
def predict_chunk(K, c0):
    """F_q-rule for all targets with first coordinate c0 (array over (v2,v3,v4))"""
    q = K.q
    ax = np.arange(q, dtype=np.int64)
    v2, v3, v4 = [g_.reshape(-1) for g_ in np.meshgrid(ax, ax, ax, indexing="ij")]
    mul, add = K.mul, K.add
    cst = lambda a_, b_=1: np.full_like(v2, K.from_fmpq(fmpq(a_, b_)))
    if c0 == 0:
        mm = cst(51, 29)
        Th = add[add[mul[mul[v2, v2], v2], mul[mul[cst(-3), mm], mul[v2, v3]]], mul[mul[cst(3), mul[mm, mm]], v4]]
        ncube = np.zeros(q, dtype=np.int64)
        for jv in range(1, q):
            ncube[K.mul[K.mul[jv, jv], jv]] += 1
        return 1 + ncube[Th]
    cc = np.full_like(v2, c0)
    c2 = mul[cc, cc]; c3 = mul[c2, cc]
    Y = [mul[cc, v2], mul[c2, v3], mul[c3, v4]]
    dd = [mul[cst(29), add[Y[i], cst(-int(Yst[i].p), int(Yst[i].q))]] for i in range(3)]
    Av = dd[0]
    Bv = add[dd[1], mul[cst(-1, 4), dd[0]]]
    Cv = add[add[dd[2], mul[cst(-1, 4), dd[1]]], mul[cst(-3, 20), dd[0]]]
    nsq = np.zeros(q, dtype=np.int64)
    for jv in range(1, q):
        nsq[K.mul[jv, jv]] += 1
    pred = np.zeros_like(v2)
    i120 = cst(1, 120)
    for t0 in range(q):
        tv = np.full_like(v2, t0)
        t2 = mul[tv, tv]; t3 = mul[t2, tv]; t4 = mul[t3, tv]; t5 = mul[t4, tv]
        Hv = add[Av, mul[cst(80), t3]]
        Kv = add[add[Cv, mul[cst(-32), t5]], mul[mul[cst(-1), Av], t2]]
        Uv = mul[i120, add[add[mul[cst(20), t4], mul[Av, tv]], mul[cst(-1), Bv]]]
        Rv = add[mul[Kv, Kv], mul[cst(-1), mul[mul[Hv, Hv], Uv]]]
        Mv = add[add[mul[Hv, Hv], mul[mul[cst(480), tv], Kv]], mul[mul[cst(57600), t2], Uv]]      # R' = -H M/120
        simple = (Rv == 0) & (Hv != 0) & (Mv != 0)
        pred += simple.astype(np.int64)
        if t0 != 0:
            dbl = (Hv == 0) & (Kv == 0)
            pred += np.where(dbl, nsq[Uv], 0)
    return pred


def brute(K):
    q = K.q
    cnt = K.fibre_counts(FT, 4)
    mism = 0
    sizes = set()
    for c0 in range(q):
        pred = predict_chunk(K, c0)
        blk = cnt[c0*q**3:(c0 + 1)*q**3]
        mism += int((pred != blk).sum())
        sizes |= set(int(v) for v in np.unique(blk))
    return mism, sizes, int(cnt.sum())


fields = [(7, 1), (11, 1), (13, 1)] + ([(7, 2)] if BIG else [])
for p, k in fields:
    Kf = Fq(p, k)
    ts = time.time()
    mism, sizes, tot = brute(Kf)
    check(mism == 0 and tot == Kf.q**4, "F_%d: brute-force fibre sizes of the expanded F5 over all %d targets equal the simplified rule over the field "
          "(simple roots; +#sqrt(U) at H=K=0, t != 0; boundary 1+#cube roots).  Sizes met %s  (%.0fs)" % (Kf.q, Kf.q**4, sorted(sizes), time.time() - ts))

print("elapsed %.1fs" % (time.time() - T0))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
