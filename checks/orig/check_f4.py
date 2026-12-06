"""Gao's F4: independent exact rebuild of the fibre classification (paper, Sec. 3).
Data: Gao v2 Sec. 7.1 (compact sweep data).  Prints PASS/FAIL, exits non-zero on failure.
Nothing is taken from the workspace checkers."""
import sys, random, time
import sympy as sp
from sympy import Rational as Q
from flint import fmpq_poly, fmpq

def FQ(v):
    v = sp.Rational(v)
    return fmpq(int(v.p), int(v.q))
from gao_maps import *
from modp import fibre_table

random.seed(20261206)
t0 = time.time()
ok = True


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    ok = ok and bool(cond)


F = F4_map()
check([sp.Poly(f, x, y, z, t_).total_degree() for f in F] == [4, 11, 12, 21], "F4 component degrees 4,11,12,21")
check(sp.expand(sp.Matrix(F).jacobian([x, y, z, t_]).det()) == Q(-44, 9), "Jacobian determinant = -44/9")

# ---- (1) sweep reduction
(s, a, g), S = F4_sweep()
Y1, Y2, Y3 = sp.symbols("Y1 Y2 Y3")
combo = sp.expand(S[2] - 2*s*S[1] + s**2*S[0])
check(sp.diff(combo, g) == 0, "g cancels from S3 - 2 s S2 + s^2 S1")
a_s = sp.solve(combo - (Y3 - 2*s*Y2 + s**2*Y1), a)[0]
gam_s = sp.expand(Y1 - (S[0] - g).subs(a, a_s))          # first sweep equation
R = sp.expand((S[1] - g*s).subs(a, a_s) + s*gam_s - Y2)    # second sweep equation with g = gamma(s)
A0, B0, D0 = sp.symbols("A0 B0 D0")
Pshape = s**5 + s**4 + A0*s**3 + B0*s**2 + D0*s + B0 + 6
sol = sp.solve(sp.Poly(sp.expand(9*R - Pshape), s).coeffs(), [A0, B0, D0], dict=True)
check(len(sol) == 1 and sol[0][A0] == 4 + Q(9, 2)*Y1 and sol[0][B0] == -6 - 9*Y2 and sol[0][D0] == 9*Y1 + Q(9, 2)*Y3,
      "9 R = P = s^5+s^4+A s^3+B s^2+D s+B+6, A=4+9Y1/2, B=-6-9Y2, D=9Y1+9Y3/2")
check(sp.expand(sp.diff(R, s) - gam_s - s*R) == 0, "identity R' - gamma = s R (Gao's R4 = 2R)")
eq3 = sp.expand(S[2].subs({a: a_s, g: gam_s}) - Y3)
check(sp.rem(sp.Poly(eq3, s), sp.Poly(R, s)).is_zero, "third sweep equation holds modulo R")


def Pcoeffs(c, v2, v3, v4):
    Y = (c*v2, c**2*v3, c*v4)
    return (4 + Q(9, 2)*Y[0], -6 - 9*Y[1], 9*Y[0] + Q(9, 2)*Y[2])


def Ppoly(c, v2, v3, v4):
    A_, B_, D_ = Pcoeffs(c, v2, v3, v4)
    return fmpq_poly([FQ(B_ + 6), FQ(D_), FQ(B_), FQ(A_), 1, 1])


def target_from_P(A_, B_, D_, c=1):
    y1 = (A_ - 4)/Q(9, 2)
    y2 = -(B_ + 6)/9
    y3 = (D_ - 9*y1)/Q(9, 2)
    return (Q(c), y1/c, y2/c**2, y3/c)


def lift(c, v2, v3, v4, root):
    Y = (c*v2, c**2*v3, c*v4)
    sub = {Y1: Y[0], Y2: Y[1], Y3: Y[2], s: root}
    asub = a_s.subs(sub)
    gam = gam_s.subs(sub)
    xx = c/gam
    u1 = root/gam
    u2 = asub/gam
    xz = u1 - 1
    xy = Q(9, 22)*(u2 + Q(7, 9) - Q(8, 3)*xz)
    x2t = gam - 1 - xy
    return (xx, xy/xx, xz/xx, x2t/xx**2)


def evalF(Fm, pt):
    return tuple(f.subs(dict(zip((x, y, z, t_), pt)), simultaneous=True) for f in Fm)


def expr_of(P):
    return sum(sp.Rational(int(c_.p), int(c_.q))*s**i for i, c_ in enumerate(P.coeffs()))


def nsimple(P):
    """simple roots over Q-bar by exact factorisation over Q (independent of the gcd formula)"""
    fl = sp.factor_list(sp.Poly(expr_of(P), s))[1]
    return sum(sp.degree(f, s) for f, m in fl if m == 1)


def count_gcd(P):
    d = P.gcd(P.derivative())
    return P.degree() - 2*d.degree() + d.gcd(P.derivative().derivative()).degree()


# ---- (2) rational five-point fibre
tgt = (Q(1), Q(-13, 6), Q(-5, 18), Q(97, 18))
Pp = Ppoly(*tgt)
rr = sp.roots(sp.Poly(expr_of(Pp), s))
check(len(rr) == 5 and all(m == 1 for m in rr.values()) and all(sp.Rational(r_).is_rational for r_ in rr),
      "target (1,-13/6,-5/18,97/18): P has five distinct rational roots %s" % sorted(rr))
pts = [lift(*tgt, r_) for r_ in rr]
check(all(evalF(F, p_) == tgt for p_ in pts) and len(set(pts)) == 5,
      "five distinct rational source points map exactly onto that target (exact substitution into the expanded F4)")

# ---- (3) classification of multiplicity patterns
rho = sp.symbols("rho")
sig = (-1 - 3*rho)/2
P32 = sp.Poly(sp.expand((s - rho)**3*(s - sig)**2), s)
h = 3*rho**5 + 2*rho**4 + 2*rho**3 - 2*rho**2 - rho + 8
check(sp.expand(P32.coeff_monomial(1) - P32.coeff_monomial(s**2) - 6 + Q(3, 4)*h) == 0,
      "pattern (3,2): [s^0]P - [s^2]P - 6 = -3 h(rho)/4, h = 3r^5+2r^4+2r^3-2r^2-r+8")
check(sp.gcd(h, sp.diff(h, rho)) == 1 and len(sp.factor_list(h)[1]) == 1 and sp.factor_list(h)[1][0][1] == 1,
      "h is squarefree and irreducible over Q, so exactly five complex rho, none rational")
check(h.subs(rho, -Q(1, 5)) != 0, "h(-1/5) != 0 (rho != sigma)")
P5 = sp.Poly(sp.expand((s + Q(1, 5))**5), s)
check(P5.coeff_monomial(1) - P5.coeff_monomial(s**2) - 6 != 0, "pattern (5): the relation [s^0]-[s^2]=6 fails")
wit = {"1^5": s**5 + s**4 + 6, "2,1^3": s**2*(s - 1)*(s**2 + 2*s + 6), "3,1^2": (s + 1)**3*(s**2 - 2*s - Q(1, 2))}
sizes_w = []
for name, Pw in wit.items():
    pc = sp.Poly(sp.expand(Pw), s)
    check(pc.coeff_monomial(s**5) == 1 and pc.coeff_monomial(s**4) == 1 and pc.coeff_monomial(1) - pc.coeff_monomial(s**2) == 6,
          "rational witness for pattern %s satisfies the shape relation" % name)
    fl = sp.factor_list(pc)[1]
    sizes_w.append(sum(sp.degree(f, s) for f, m in fl if m == 1))
check(sizes_w == [5, 3, 2], "witness sizes 5, 3, 2")
r_ = sp.symbols("r")
for name, fam, bad_loci in [("2,2,1  s^2 (s-r)^2 (s+1+2r)", sp.expand(s**2*(s - r_)**2*(s + 1 + 2*r_)), [r_, 1 + 3*r_ + 0*r_ + 1 - 1, 1 + 2*r_ + r_, 1 + 2*r_]),
                            ("4,1    (s-r)^4 (s+1+4r)", sp.expand((s - r_)**4*(s + 1 + 4*r_)), [1 + 5*r_])]:
    pc = sp.Poly(fam, s)
    rel = sp.factor(pc.coeff_monomial(1) - pc.coeff_monomial(s**2) - 6)
    print("     pattern", name, " relation:", rel)
    check(pc.coeff_monomial(s**4) == 1 and sp.degree(rel, r_) >= 1, "pattern %s: s^4 coefficient 1 and the relation is a nonconstant polynomial in r" % name.split()[0])
    # exactness: the relation's roots must avoid all coincidences between the prescribed roots
    relp = sp.numer(sp.together(rel))
    for fac, m in sp.factor_list(relp)[1]:
        if sp.degree(fac, r_) == 0:
            continue
        for loc in bad_loci:
            check(sp.resultant(fac, loc, r_) != 0 or sp.degree(fac, r_) == 0, "   roots of factor of degree %d avoid coincidence locus %s" % (sp.degree(fac, r_), loc))
# the sizes: 4 simple roots would need five distinct simple roots minus one -- impossible
print("     partitions of 5 and #simple roots: (1^5)=5 (2,1^3)=3 (3,1^2)=2 (2,2,1)=1 (4,1)=1 (3,2)=0 (5)=impossible")

# ---- (4) boundary c = 0
Fb = [sp.expand(f.subs(x, 0)) for f in F]
check(Fb[0] == 0 and sp.Matrix([Fb[1], Fb[3]]).jacobian([y, z]).det() == -2 and sp.diff(Fb[2], t_) == -Q(22, 9),
      "x=0: (y,z)->(v2,v4) linear of determinant -2, and v3 has t-coefficient -22/9: exactly one point per boundary target")
j, u1_, u2_, hh = sp.symbols("j u1 u2 hh")
sw = [sp.expand(S[i].subs({s: g*u1_, a: g*u2_})) for i in range(3)]
tw = [sp.cancel(sw[0]/g).subs(g, 0), sp.cancel(sw[1]/g**2).subs(g, 0), sp.cancel(sw[2]/g).subs(g, 0)]
vv = [tw[0]*j, tw[1]*j**2, tw[2]*j]
print("     gamma=0 chart (x != 0): v2,v3,v4 =", [sp.factor(e) for e in vv])
Lh = vv[0] + vv[2]/2
Delta = sp.expand(Lh**2 - Q(8, 3)*vv[1])
check(sp.expand(Delta.subs(u1_, hh/j) - j**2) == 0 and sp.expand(Lh.subs(u1_, hh/j) - j - 4*hh/3) == 0
      and sp.expand(vv[1].subs(u1_, hh/j) - hh*j - 2*hh**2/3) == 0,
      "gamma=0 chart: with h=u1/x: L=v2+v4/2=j+4h/3, v3=jh+2h^2/3, hence L^2-8v3/3=j^2")
check(sp.expand(vv[2] - 2*(u1_ + u2_)*j) == 0, "and v4 = 2(u1+u2) j determines u2 from (j,h)")

# ---- (5) 200 exact targets
def rnd(lo=-6, hi=6, den=4):
    return Q(random.randint(lo, hi), random.randint(1, den))


tests = []
for _ in range(60):
    tests.append((Q(random.randint(1, 5), random.randint(1, 3)), rnd(), rnd(), rnd()))
A_, B_, D_ = sp.symbols("A_ B_ D_")
Pgen = s**5 + s**4 + A_*s**3 + B_*s**2 + D_*s + B_ + 6
while len(tests) < 180:
    r0 = rnd(-4, 4, 3)
    mult = random.choice([2, 2, 3, 3])
    conds = [sp.diff(Pgen, s, i).subs(s, r0) for i in range(mult)]
    fv = random.sample([A_, B_, D_], 3 - mult)
    fixed = {w_: rnd(-5, 5, 3) for w_ in fv}
    unk = [w_ for w_ in (A_, B_, D_) if w_ not in fv]
    sl = sp.solve([cn.subs(fixed) for cn in conds], unk, dict=True)
    if not sl:
        continue
    vals = dict(fixed)
    vals.update(sl[0])
    if not all(k in vals and vals[k].is_rational for k in (A_, B_, D_)):
        continue
    tests.append(target_from_P(vals[A_], vals[B_], vals[D_], Q(random.randint(1, 4), random.randint(1, 3))))
while len(tests) < 200:
    v2_, v4_ = rnd(), rnd()
    v3_ = (v2_ + v4_/2)**2*Q(3, 8) if random.random() < 0.5 else rnd()
    tests.append((Q(0), v2_, v3_, v4_))
sizes = {}
bad = 0
for tg in tests:
    c, v2, v3, v4 = tg
    if c == 0:
        D = (v2 + v4/2)**2 - Q(8, 3)*v3
        pred = 1 if D == 0 else 3
        sol0 = sp.solve([Fb[1] - v2, Fb[3] - v4], [y, z], dict=True)[0]
        tsol = sp.solve(Fb[2].subs(sol0) - v3, t_)[0]
        pre_ok = evalF(F, (0, sol0[y], sol0[z], tsol)) == (0, v2, v3, v4)
        sizes[pred] = sizes.get(pred, 0) + 1
        if not pre_ok:
            bad += 1
        continue
    P = Ppoly(*tg)
    pred = count_gcd(P)
    ind = nsimple(P)
    liftok = True
    for f, m in sp.factor_list(sp.Poly(expr_of(P), s))[1]:
        if m == 1 and sp.degree(f, s) == 1:
            liftok = liftok and evalF(F, lift(*tg, sp.solve(f.as_expr(), s)[0])) == tg
    sizes[pred] = sizes.get(pred, 0) + 1
    if pred != ind or not liftok:
        bad += 1
check(bad == 0 and len(tests) == 200, "200 rational targets: gcd formula = factor count; rational simple roots lift to exact preimages")
print("     sizes met in the sample:", dict(sorted(sizes.items())))


# ---- (6) brute force over F_p^4
def pred_p(c, v2, v3, v4, p):
    inv = lambda n_: pow(n_, -1, p)
    if c == 0:
        D = ((v2 + v4*inv(2))**2 - 8*v3*inv(3)) % p
        if D == 0:
            return 1
        return 1 + sum(1 for jj in range(1, p) if (jj*jj - D) % p == 0)
    Y = (c*v2 % p, c*c*v3 % p, c*v4 % p)
    A = (4 + 9*Y[0]*inv(2)) % p
    B = (-6 - 9*Y[1]) % p
    D = (9*Y[0] + 9*Y[2]*inv(2)) % p
    cnt = 0
    for r0 in range(p):
        val = (r0**5 + r0**4 + A*r0**3 + B*r0**2 + D*r0 + B + 6) % p
        der = (5*r0**4 + 4*r0**3 + 3*A*r0**2 + 2*B*r0 + D) % p
        if val == 0 and der != 0:
            cnt += 1
    return cnt


for p in (7, 13):
    cnt = fibre_table(F, (x, y, z, t_), p)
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
    check(mism == 0 and cnt.sum() == p**4,
          "p=%d: all %d targets: brute-force F_p-fibre size over F_p^4 equals the sweep prediction (sizes %s)" % (p, p**4, sorted(hist)))
print("elapsed %.1fs" % (time.time() - t0))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
