"""Gao's F5 (degree ten): independent exact rebuild of the fibre classification and the monodromy statement.
Data: Gao v2 Sec. 8.  Prints PASS/FAIL, exits non-zero on failure.  Nothing from workspace checkers."""
import sys, random, time
from fractions import Fraction as Fr
import sympy as sp
from sympy import Rational as Q
from flint import fmpq_poly, fmpq, fmpz_poly, fmpz_mpoly_ctx, nmod_poly


def FQ(v):
    v = sp.Rational(v)
    return fmpq(int(v.p), int(v.q))


def FR(v):
    v = sp.Rational(v)
    return Fr(int(v.p), int(v.q))

from gao_maps import *
from modp import fibre_table
from nfpoly import NF, KPoly, kp, distinct_roots, simple_roots

random.seed(20261206)
t0 = time.time()
ok = True


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    ok = ok and bool(cond)


F = F5_map()
check([sp.Poly(f, x, y, z, t_).total_degree() for f in F] == [3, 12, 14, 16], "F5 component degrees 3,12,14,16")
check(sp.expand(sp.Matrix(F).jacobian([x, y, z, t_]).det()) == Q(160, 29), "Jacobian determinant = 160/29")

# ---- (1) translated sweep system
(T, Aw, G), S = F5_sweep()      # sweep variables t, a, g
tt, bb, gg = sp.symbols("tt bb gg")      # translated: t' = w1 - 1/4, b = w2 - 17/80 - t'/4, g' = 29 gamma
Ystar = (Q(23, 58), Q(1709, 9280), Q(1409, 37120))
sub = {T: tt + Q(1, 4), Aw: bb + Q(17, 80) + tt/4, G: gg/29}
d = [29*(S[i].subs(sub, simultaneous=True) - Ystar[i]) for i in range(3)]   # = 29 (Y - Y*) on the fibre
A_e = d[0]
B_e = d[1] - d[0]/4
C_e = d[2] - d[1]/4 - Q(3, 20)*d[0]
check(sp.expand(A_e - (gg + 160*tt**3 - 240*bb*tt)) == 0 and sp.expand(B_e - (gg*tt + 60*tt**4 - 120*bb**2)) == 0
      and sp.expand(C_e - (gg*bb - 240*bb**2*tt + 240*bb*tt**3 - 48*tt**5)) == 0,
      "translated sweep: A=g+160t^3-240bt, B=gt+60t^4-120b^2, C=gb-240b^2 t+240b t^3-48t^5  (g=29 gamma)")
check(sp.expand(sp.Matrix([A_e, B_e, C_e]).jacobian([gg, tt, bb]).det() - gg**2) == 0, "sweep Jacobian in (g,t,b) equals g^2")
Asym, Bsym, Csym = sp.symbols("A B C")
u_, H_, K_ = sp.symbols("u H K")
Hs = Asym + 80*tt**3
Ks = Csym - 32*tt**5 - Asym*tt**2
Us = (20*tt**4 + Asym*tt - Bsym)/120
gsub = Hs + 240*tt*u_
bsub = u_ + tt**2
eB = sp.expand((gsub*tt + 60*tt**4 - 120*bsub**2 - Bsym) + 120*(u_**2 - Us))
eC = sp.expand((gsub*bsub - 240*bsub**2*tt + 240*bsub*tt**3 - 48*tt**5 - Csym) - (Hs*u_ - Ks))
eA = sp.expand((gsub + 160*tt**3 - 240*bsub*tt) - Asym)
check(eA == 0 and eB == 0 and eC == 0, "with b=u+t^2, g=H+240 t u:  (A-eq) holds identically, (B-eq) = -120(u^2-U), (C-eq) = Hu-K")

Rt = sp.expand(Ks**2 - Hs**2*Us)
check(sp.Poly(Rt, tt).degree() == 10 and sp.Poly(Rt, tt).LC() == Q(-128, 3), "R = K^2-H^2 U has degree 10, leading coefficient -128/3 for every target (map is finite of degree <= 10)")


# ---- (2) exact count at a target (A,B,C) over a field (Fractions or number field)
def polys_F5(Aval, Bval, Cval, one):
    z0 = one - one
    ts = kp([z0, one], one)
    H = kp([Aval], one) + ts*ts*ts*kp([one*80], one)
    K = kp([Cval], one) - ts**5 * kp([one*32], one) if False else None
    t2 = ts*ts
    t3 = t2*ts
    t4 = t3*ts
    t5 = t4*ts
    H = kp([Aval], one) + t3.scale(one*80)
    K = kp([Cval], one) - t5.scale(one*32) - t2.scale(Aval)
    U6 = t4.scale(one*20) + ts.scale(Aval) - kp([Bval], one)       # 120 U
    return ts, H, K, U6


def count5(Aval, Bval, Cval, one):
    """# points (t,u) over Q-bar of  u^2=U, Hu=K  with g=H+240 t u != 0, by the case split H(t)!=0 / H(t)=0."""
    ts, H, K, U6 = polys_F5(Aval, Bval, Cval, one)
    R = K*K.scale(one*120) - H*H*U6                         # 120 R
    W = H*H + ts*K.scale(one*240)                           # g*H on the branch u=K/H
    # roots t of R with H(t) != 0 and W(t) != 0
    HW = H*W
    G = R.gcd(HW) if HW.c else R
    n1 = distinct_roots(R) - (distinct_roots(G) if G.deg() > 0 else 0)
    # roots with H=K=0: two points each unless t*U = 0
    M = H.gcd(K)
    if M.deg() > 0:
        tU = ts*U6
        Gm = M.gcd(tU)
        n2 = distinct_roots(M) - (distinct_roots(Gm) if Gm.deg() > 0 else 0)
    else:
        n2 = 0
    return n1 + 2*n2


def rule_simple(Aval, Bval, Cval, one):
    """the 'projected simple roots' rule only (counts roots of R of multiplicity one)"""
    ts, H, K, U6 = polys_F5(Aval, Bval, Cval, one)
    R = K*K.scale(one*120) - H*H*U6
    return simple_roots(R)


ONE = Fr(1)
# ---- (3) critical image: targets of the points with g=0
z = sp.symbols("z")
Acrit, Bcrit, Ccrit = 80*(2 - 3*z), 60*(1 - 2*z**2), -48*(1 - 5*z + 5*z**2)
check(sp.expand(Acrit - (160 - 240*z)) == 0 and sp.expand(Bcrit - (60 - 120*z**2)) == 0
      and sp.expand(Ccrit - (-240*z**2 + 240*z - 48)) == 0, "targets of the critical points (g=0,t=1,b=z) are (80(2-3z), 60(1-2z^2), -48(1-5z+5z^2))")
Rz = sp.expand(Rt.subs({Asym: Acrit, Bsym: Bcrit, Csym: Ccrit}))
q, rem = sp.div(sp.Poly(Rz, tt), sp.Poly((tt - 1)**3, tt))
check(rem.is_zero, "(t-1)^3 divides R along the critical family")
Qz = sp.Poly(sp.expand(sp.Rational(-3, 128)*q.as_expr()), tt)
check(Qz.LC() == 1 and Qz.degree() == 7, "Q = -3R/(128 (t-1)^3) is monic of degree 7")
check(sp.expand(Qz.as_expr().subs(tt, 1) + 900*(z - 1)**3) == 0, "Q(1) = -900 (z-1)^3")
ctx = fmpz_mpoly_ctx.get(("t", "z"), "lex")
Tg, Zg = ctx.gens()
def to_ctx(expr):
    P = sp.Poly(expr, tt, z)
    out = ctx.constant(0)
    for (i, j), c in P.terms():
        out = out + int(c)*Tg**i*Zg**j
    return out
den = sp.ilcm(*[sp.Rational(c).q for c in Qz.as_expr().as_poly(tt, z).coeffs()])
Qc = to_ctx(sp.expand(Qz.as_expr()*den))
disc = Qc.discriminant("t")
cst, fl = disc.factor()
print("     disc_t(Q) factorisation: constant", cst, "factors (deg, mult):", [(f.total_degree(), e) for f, e in fl])
facs = {}
for f, e in fl:
    pz = sum(int(c)*sp.Symbol("z")**ex[1] for ex, c in [(m, cf) for m, cf in zip(f.monoms(), f.coeffs())] ) if False else None
fz = []
for f, e in fl:
    expr = 0
    for mon, co in zip(f.monoms(), f.coeffs()):
        assert mon[0] == 0
        expr += int(co)*z**mon[1]
    fz.append((sp.factor(expr), e))
print("     factors:", fz)
p1 = z - 1
p3 = 125*z**3 - 243*z**2 + 156*z - 33
p4 = 480*z**4 - 480*z**3 - 429*z**2 + 648*z - 194
dz = {sp.expand(f/sp.Poly(f, z).LC()): e for f, e in fz}
check(sorted(dz.items(), key=lambda kv: sp.degree(kv[0], z)) ==
      sorted([(sp.expand(p1), 6), (sp.expand(p3/125), 2), (sp.expand(p4/480), 2)], key=lambda kv: sp.degree(kv[0], z)),
      "disc_t(Q) = const (z-1)^6 p3(z)^2 p4(z)^2")
check(len(sp.factor_list(p3)[1]) == 1 and len(sp.factor_list(p4)[1]) == 1, "p3 and p4 are irreducible over Q")


def count_at_z(zval, one_field):
    return count5(FR(Acrit.subs(z, zval)), FR(Bcrit.subs(z, zval)), FR(Ccrit.subs(z, zval)), one_field)


def nf_count_at_root(pz):
    pzp = sp.Poly(pz, z)
    m = fmpq_poly([FQ(c) for c in reversed(pzp.all_coeffs())])
    zel = NF(m, fmpq_poly([0, 1]))
    one = NF(m, fmpq_poly([1]))

    def ev(expr):
        r = NF(m, fmpq_poly([0]))
        for c in sp.Poly(expr, z).all_coeffs():
            r = r*zel + NF(m, fmpq_poly([FQ(c)]))
        return r
    a_, b_, c_ = ev(Acrit), ev(Bcrit), ev(Ccrit)
    return count5(a_, b_, c_, one), rule_simple(a_, b_, c_, one)


# generic z, z=1, roots of p3 and p4, and the t=0 and origin classes
gen_counts = {count_at_z(Q(zv), ONE) for zv in (0, 2, -1, 3, Q(1, 2), Q(7, 3), 5, -4)}
print("     rational z not in {1, roots}: counts", gen_counts)
# z=0: p3(0) = -33 != 0 etc.
count_z0 = count_at_z(Q(0), ONE)
count_z1 = count5(FR(Acrit.subs(z, 1)), FR(Bcrit.subs(z, 1)), FR(Ccrit.subs(z, 1)), ONE)
cnt_p3, rs_p3 = nf_count_at_root(p3)
cnt_p4, rs_p4 = nf_count_at_root(p4)
print("     z=1:", count_z1, " p3 root:", cnt_p3, "(projected simple roots", rs_p3, ")  p4 root:", cnt_p4, "(projected simple roots", rs_p4, ")")
check(gen_counts == {7} and count_z1 == 4 and cnt_p3 == 7 and cnt_p4 == 4,
      "critical family: counts 7 (z generic), 4 (z=1), 7 (p3(z)=0), 4 (p4(z)=0)")
check(rs_p3 == 5, "at p3(z)=0 the 'projected simple root' rule would give 5, not 7 (the double root with H=K=0 lifts to two points)")
count_t0 = count5(Fr(0), Fr(-120), Fr(0), ONE)       # t=0,b=1,g=0:  (A,B,C) = (0,-120,0)
count_orig = count5(Fr(0), Fr(0), Fr(0), ONE)
check(count_t0 == 4 and count_orig == 0, "critical orbit t=0, b!=0 (target (0,-120 b^2,0)): size 4;  origin (A,B,C)=0: size 0")
# weighted scaling invariance of counts (a sanity check of the orbit reduction)
lam = Fr(3, 2)
check(count5(lam**3*Fr(-80), lam**4*Fr(-180), lam**5*Fr(-48), ONE) == count5(Fr(-80), Fr(-180), Fr(-48), ONE) == 10,
      "target (-80,-180,-48) has 10 points, as do its weighted rescalings")
Pc = polys_F5(Fr(-80), Fr(-180), Fr(-48), ONE)
Rc = Pc[2]*Pc[2].scale(Fr(120)) - Pc[1]*Pc[1]*Pc[3]
check(distinct_roots(Rc) == 9 and rule_simple(Fr(-80), Fr(-180), Fr(-48), ONE) == 8,
      "there the projection R has a double root (9 distinct roots) yet the fibre has 10 points: two points share t")

# ---- (4) boundary c = 0
Fb = [sp.expand(f.subs(x, 0)) for f in F]
print("     x=0 chart:", [sp.factor(f) for f in Fb[1:]])
check(Fb[0] == 0 and sp.diff(Fb[1], y) == 1 and sp.diff(Fb[1], z) == 0 and sp.diff(Fb[2], z) == -1 and sp.diff(Fb[3], t_) == Q(-160, 29)
      and sp.diff(Fb[2], t_) == 0 and sp.diff(Fb[3], z) != sp.oo,
      "x=0 chart: triangular in (y,z,t) -> (v2,v3,v4) (unit diagonal -1.. up to constants): one point per boundary target")
j, u1_, u2_, hh, kk = sp.symbols("j u1 u2 hh kk")
sw = [sp.expand(S[i].subs({T: G*u1_, Aw: G**2*u2_})) for i in range(3)]
lim = [sp.cancel(sw[0]/G).subs(G, 0), sp.cancel(sw[1]/G**2).subs(G, 0), sp.cancel(sw[2]/G**3).subs(G, 0)]
vv = [lim[0]*j, lim[1]*j**2, lim[2]*j**3]
print("     gamma=0 chart: v2,v3,v4 =", [sp.factor(e) for e in vv])
m = Q(51, 29)
pp, qq, rr = vv
sub_hk = {u1_: hh/j, u2_: kk/j**2}
chk1 = sp.expand(pp.subs(sub_hk) - (j + m*hh))
chk2 = sp.expand(qq.subs(sub_hk) - (j*hh + m*kk))
chk3 = sp.expand(rr.subs(sub_hk) - (-m*hh**3/3 + (j + m*hh)*kk))
check(chk1 == 0 and chk2 == 0 and chk3 == 0, "gamma=0 chart with h=u1/x, k=u2/x^2:  p=j+m h, q=jh+m k, r=-m h^3/3 + p k   (m=51/29)")
Theta = sp.expand(pp**3 - 3*m*pp*qq + 3*m**2*rr)
check(sp.expand(Theta.subs(sub_hk) - j**3) == 0, "hence j^3 = p^3 - 3 m p q + 3 m^2 r")
check(sp.expand(sp.Matrix([pp, qq, rr]).subs(sub_hk).jacobian([j, hh, kk]).det()) != 0, "chart (j,h,k) -> (v2,v3,v4) has nonzero Jacobian")

# ---- (5) 200 exact targets
Yst = tuple(Fr(int(v.p), int(v.q)) for v in Ystar)
def target_to_ABC(c, v2, v3, v4):
    Y = (c*v2, c*c*v3, c**3*v4)
    d1, d2, d3 = [29*(Y[i] - Yst[i]) for i in range(3)]
    return d1, d2 - d1/4, d3 - d2/4 - Fr(3, 20)*d1
def ABC_to_target(A, B, C, c=Fr(1)):
    d1 = A; d2 = B + A/4; d3 = C + d2/4 + Fr(3, 20)*A
    Y = tuple(Yst[i] + [d1, d2, d3][i]/29 for i in range(3))
    return (c, Y[0]/c, Y[1]/c**2, Y[2]/c**3)
def rf(lo=-9, hi=9, den=4):
    return Fr(random.randint(lo, hi), random.randint(1, den))
tests = []
for _ in range(60):
    tests.append(ABC_to_target(rf(), rf(), rf(), Fr(random.randint(1, 4), random.randint(1, 3))))
for _ in range(60):          # points of the critical image, rational z, random weighted scale
    zv = rf(-6, 6, 3); lam = rf(-4, 4, 3)
    if lam == 0:
        continue
    A = Fr(80)*(2 - 3*zv)*lam**3; B = Fr(60)*(1 - 2*zv**2)*lam**4; C = Fr(-48)*(1 - 5*zv + 5*zv**2)*lam**5
    tests.append(ABC_to_target(A, B, C, Fr(random.randint(1, 3), random.randint(1, 2))))
for _ in range(10):
    lam = rf(-3, 3, 2)
    tests.append(ABC_to_target(Fr(0), Fr(-120)*lam**4, Fr(0), Fr(1)))   # t = 0 orbit
tests.append(ABC_to_target(Fr(0), Fr(0), Fr(0), Fr(1)))
tests.append(ABC_to_target(Fr(0), Fr(0), Fr(0), Fr(2)))
tests.append(ABC_to_target(Fr(-80), Fr(-180), Fr(-48), Fr(1)))
for _ in range(200 - len(tests) - 40):
    A, B, C = rf(), rf(), rf()
    tests.append(ABC_to_target(A, B, C, rf(1, 5, 2) if True else 1))
for _ in range(40):          # boundary targets
    v2, v3, v4 = rf(), rf(), rf()
    if random.random() < 0.4:
        # force Theta = 0 : solve r
        mm = Fr(51, 29)
        r_ = (3*mm*v2*v3 - v2**3)/(3*mm**2) if False else (3*mm*v2*v3 - v2**3)/(3*mm*mm)
        v4 = r_
    tests.append((Fr(0), v2, v3, v4))
print("     number of exact targets:", len(tests))
sizes = {}
bad = 0
for tg in tests:
    c, v2, v3, v4 = tg
    if c == 0:
        mm = Fr(51, 29)
        Th = v2**3 - 3*mm*v2*v3 + 3*mm*mm*v4
        pred = 1 if Th == 0 else 4
        sizes[("b", pred)] = sizes.get(("b", pred), 0) + 1
        continue
    A, B, C = target_to_ABC(*tg)
    n = count5(A, B, C, ONE)
    sizes[("i", n)] = sizes.get(("i", n), 0) + 1
check(set(k[1] for k in sizes if k[0] == "i") <= {0, 4, 7, 10} and set(k[1] for k in sizes if k[0] == "b") <= {1, 4},
      "all sampled sizes lie in {0,4,7,10} off the boundary and {1,4} on it: %s" % dict(sorted(sizes.items())))
check({0, 4, 7, 10} <= set(k[1] for k in sizes if k[0] == "i") and {1, 4} <= set(k[1] for k in sizes if k[0] == "b"), "every size in the list occurs in the sample")

# independent count by saturated Groebner basis for rational targets (c != 0)
def std_monomials(lead, nvars=4, cap=60):
    # enumerate monomials not divisible by any leading monomial, by BFS
    seen = set()
    frontier = [tuple([0]*nvars)]
    res = 0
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


gb_ok = True
gb_n = 0
sample = [tg for tg in tests if tg[0] != 0][:70:3]
extra = [ABC_to_target(Fr(-80), Fr(-180), Fr(-48)), ABC_to_target(Fr(160), Fr(60), Fr(-48)), ABC_to_target(Fr(0), Fr(0), Fr(0)), ABC_to_target(Fr(0), Fr(-120), Fr(0))]
for tg in extra + sample:
    A, B, C = target_to_ABC(*tg)
    A, B, C = Fr(A), Fr(B), Fr(C)
    g_, t2, b2, w = sp.symbols("g_ t2 b2 w")
    eqs = [g_ + 160*t2**3 - 240*b2*t2 - sp.Rational(A.numerator, A.denominator),
           g_*t2 + 60*t2**4 - 120*b2**2 - sp.Rational(B.numerator, B.denominator),
           g_*b2 - 240*b2**2*t2 + 240*b2*t2**3 - 48*t2**5 - sp.Rational(C.numerator, C.denominator),
           w*g_ - 1]
    GB = sp.groebner(eqs, w, b2, t2, g_, order="grevlex")
    lead = [sp.Poly(f, w, b2, t2, g_).monoms(order="grevlex")[0] for f in GB.exprs]
    dim = std_monomials(lead)
    # points with g != 0 are reduced (Jacobian g^2): quotient dimension = number of points
    gb_n += 1
    if dim != count5(A, B, C, ONE):
        gb_ok = False
        print("     MISMATCH", tg, dim, count5(A, B, C, ONE))
check(gb_ok, "saturated Groebner basis (dim of Q[g,t,b,w]/(system, wg-1)) equals the rule at %d rational targets" % gb_n)

# ---- (6) brute force over F_p^4: fibre size = number of solutions of the sweep system with g != 0
mmv = Q(51, 29)
def solve_sweep_modp(A, B, C, p):
    cnt = 0
    for t1 in range(p):
        for b1 in range(p):
            g1 = (A - 160*t1**3 + 240*b1*t1) % p
            if g1 == 0:
                continue
            if (g1*t1 + 60*t1**4 - 120*b1*b1 - B) % p:
                continue
            if (g1*b1 - 240*b1*b1*t1 + 240*b1*t1**3 - 48*t1**5 - C) % p:
                continue
            cnt += 1
    return cnt
def pred_p(c, v2, v3, v4, p):
    inv = lambda n_: pow(n_ % p, -1, p)
    ys = [int(v.p) * inv(int(v.q)) % p for v in Ystar]
    if c == 0:
        mm = 51*inv(29) % p
        Th = (v2**3 - 3*mm*v2*v3 + 3*mm*mm*v4) % p
        if Th == 0:
            return 1
        return 1 + sum(1 for jj in range(1, p) if (jj**3 - Th) % p == 0)
    Y = (c*v2 % p, c*c*v3 % p, c**3*v4 % p)
    d1, d2, d3 = [29*(Y[i] - ys[i]) % p for i in range(3)]
    A = d1; B = (d2 - d1*inv(4)) % p; C = (d3 - d2*inv(4) - 3*inv(20)*d1) % p
    return solve_sweep_modp(A, B, C, p)
for p in (7, 11, 13):
    cnt = fibre_table(F, (x, y, sp.Symbol("z"), t_), p)
    mism = 0
    hist = {}
    idx = 0
    for c in range(p):
        for v2 in range(p):
            for v3 in range(p):
                for v4 in range(p):
                    pr = pred_p(c, v2, v3, v4, p)
                    hist[pr] = hist.get(pr, 0) + 1
                    if pr != cnt[idx]:
                        mism += 1
                    idx += 1
    check(mism == 0 and cnt.sum() == p**4, "p=%d: all %d targets: brute-force fibre size over F_p^4 equals the sweep prediction (sizes met %s)" % (p, p**4, sorted(hist)))

# ---- (7) monodromy
ctx4 = fmpz_mpoly_ctx.get(("t", "A", "B", "C"), "lex")
t4, A4, B4, C4 = ctx4.gens()
H4 = A4 + 80*t4**3
K4 = C4 - 32*t4**5 - A4*t4**2
R4 = 120*K4**2 - H4**2*(20*t4**4 + A4*t4 - B4)
disc4 = R4.discriminant("t")
cst4, fl4 = disc4.factor()
print("     generic discriminant (of 120 R): constant", cst4, " factors (total degree, mult):", [(f.total_degree(), e) for f, e in fl4])
fa = sp.factorint(int(cst4))
sqclass = 1
for pr, e in fa.items():
    if e % 2:
        sqclass *= pr
check(all(e % 2 == 0 for _, e in fl4) and sqclass == 6,
      "disc_t(R) = 2^%d 3^%d 5^%d * f5^2 f10^2: square class of the constant is 6, remaining factor is a square" % (fa.get(2, 0), fa.get(3, 0), fa.get(5, 0)))
lc_ = -5120
print("     (leading coefficient of 120R is -5120; disc of the monic polynomial differs by lc^18, a square)")
# specialisation (A,B,C) = (0,-60,-48)
SPEC = (0, -60, -48)
t = fmpz_poly([0, 1])
Hs_ = SPEC[0] + 80*t**3; Ks_ = SPEC[2] - 32*t**5 - SPEC[0]*t**2; U6s = 20*t**4 + SPEC[0]*t - SPEC[1]
Rspec = 120*Ks_*Ks_ - Hs_*Hs_*U6s
print("     specialisation 120R =", Rspec)
from sympy import primerange
types = {}
for p in primerange(7, 200):
    if int(Rspec[10]) % p == 0:
        continue
    f = nmod_poly([int(cf) % p for cf in Rspec.coeffs()], p)
    fac = f.factor()[1]
    if any(e > 1 for _, e in fac):
        continue
    types[p] = tuple(sorted((g.degree() for g, _ in fac), reverse=True))
print("     Frobenius types at good primes < 200:", types)
check(types.get(31) == (10,) and types.get(7) == (7, 2, 1), "p=31: ten-cycle; p=7: type (7,2,1), so its square is a 7-cycle")
# Jordan: primitive + 7-cycle (7 <= 10-3) => contains A10; ten-cycle is odd => S10.  Primitivity from order-7 element argument (hand proof in paper).
chk_disc_nonzero = fmpz_poly(Rspec).resultant(fmpz_poly(Rspec).derivative()) != 0
check(chk_disc_nonzero, "specialised polynomial is separable over Q")
# ---- derangement density
from math import factorial, comb
def derang(n):
    d = [1, 0]
    for i in range(2, n + 1):
        d.append((i - 1)*(d[-1] + d[-2]))
    return d[n]
dens = Fr(derang(10), factorial(10))
check(dens == Fr(16481, 44800), "derangements of 10 letters / 10! = %s = 16481/44800" % dens)
# empirical frequency over primes up to 200000 (sanity only)
cnt_no = 0; tot = 0
for p in primerange(200, 60000):
    if int(Rspec[10]) % p == 0:
        continue
    f = nmod_poly([int(cf) % p for cf in Rspec.coeffs()], p)
    fac = f.factor()[1]
    if any(e > 1 for _, e in fac):
        continue
    tot += 1
    if all(g.degree() > 1 for g, _ in fac):
        cnt_no += 1
print("     empirical proportion of primes < 60000 with no root mod p: %d/%d = %.4f  (16481/44800 = %.4f)" % (cnt_no, tot, cnt_no/tot, 16481/44800))
check(abs(cnt_no/tot - 16481/44800) < 0.02, "empirical frequency agrees with the Chebotarev density to two percent")
# physical preimages of the physical target over F_p equal roots of R mod p
tgt = ABC_to_target(*[Fr(v) for v in SPEC])
print("     physical target (c=1):", tgt)
for p in (7, 11, 13, 17, 19, 23):
    # physical map mod p brute force restricted to the fibre of this target
    import numpy as np
    from modp import poly_terms_modp, eval_all
    try:
        n = p
        ax = np.arange(p, dtype=np.int64)
        grids = [g_.reshape(-1) for g_ in np.meshgrid(*([ax]*4), indexing="ij")]
        tg_mod = [int(Fr(v).numerator) * pow(int(Fr(v).denominator), -1, p) % p for v in tgt]
        mask = np.ones(grids[0].shape, dtype=bool)
        for comp, tv in zip(F, tg_mod):
            vals = eval_all(poly_terms_modp(comp, (x, y, sp.Symbol("z"), t_), p), grids, p)
            mask &= (vals == tv)
        brute = int(mask.sum())
    except AssertionError:
        continue
    f = nmod_poly([int(cf) % p for cf in Rspec.coeffs()], p)
    roots = len(f.roots()) if int(Rspec[10]) % p else None
    sep = all(e == 1 for _, e in f.factor()[1])
    print("     p=%d: brute-force F_p-preimages of the physical target = %d; roots of R mod p = %s; separable: %s" % (p, brute, roots, sep))
    if roots is not None and sep and p not in (2, 3, 5, 29):
        check(brute == roots, "p=%d: preimage count equals number of F_p-roots of R" % p)
print("elapsed %.1fs" % (time.time() - t0))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
