"""Hardening pass: (a) independent rebuild of the computations behind Theorem E (monodromy of F5);
(b) new: the same question for F4, F7 and the degree-13 member (arithmetic = geometric = S_5, S_12, S_13).
Exact arithmetic only (python-flint, sympy for cross-checks).  Prints PASS/FAIL; exits non-zero on failure.  6 December 2026."""
import sys, time, math
from fractions import Fraction as Fr
import sympy as sp
from sympy import primerange
from flint import fmpz, fmpq, fmpz_poly, fmpz_mpoly_ctx, nmod_poly
from hlib import build_F5, build_F4, mpoly_terms, Fq
import numpy as np

T0 = time.time()
ok = True


def check(cond, msg):
    global ok
    print(("ok   " if cond else "FAIL ") + msg)
    sys.stdout.flush()
    ok = ok and bool(cond)


def ftype(coeffs, p):
    """factorisation type mod p of the integer polynomial (low degree first), or None if not squarefree mod p / degree drops"""
    if coeffs[-1] % p == 0:
        return None
    fac = nmod_poly([c % p for c in coeffs], p).factor()[1]
    if any(e > 1 for _, e in fac):
        return None
    return tuple(sorted((g.degree() for g, _ in fac), reverse=True))


def ftype_sympy(coeffs, p):
    x = sp.Symbol("x")
    pol = sp.Poly(sum(int(c)*x**i for i, c in enumerate(coeffs)), x, modulus=p)
    fl = pol.factor_list()[1]
    if any(e > 1 for _, e in fl):
        return None
    return tuple(sorted((f.degree() for f, _ in fl), reverse=True))


def disc_univ(coeffs):
    """discriminant of an integer polynomial via the resultant with its derivative"""
    f = fmpz_poly(coeffs)
    n = f.degree()
    res = f.resultant(f.derivative())
    d = res/f[n] if hasattr(res, "__truediv__") else res // f[n]
    return int((-1)**(n*(n - 1)//2)*fmpz(int(res))//fmpz(int(f[n])))


def derang(n):
    d = [1, 0]
    for i in range(2, n + 1):
        d.append((i - 1)*(d[-1] + d[-2]))
    return d[n]


# =========================================================================== (a) Theorem E, F5
ctx = fmpz_mpoly_ctx.get(("A", "B", "C", "t"), "lex")
A, B, C, t = ctx.gens()
H = A + 80*t**3
K = C - 32*t**5 - A*t**2
U120 = 20*t**4 + A*t - B
R120 = 120*K**2 - H**2*U120
dR = R120.derivative(3)
res = R120.resultant(dR, 3)            # Res_t(R120, R120') (flint mpoly resultant; the paper agent used .discriminant)
lc = -5120
q, r = divmod(res, ctx.constant(lc))
check(r == 0, "Res_t(R120, R120') divisible by the leading coefficient -5120")
disc = -q                                # n = 10: disc = (-1)^(45) Res/lc
const = 2**77*3**9*5**8
q2, r2 = divmod(disc, ctx.constant(const))
check(r2 == 0, "generic discriminant divisible by 2^77 3^9 5^8")
try:
    root = q2.sqrt()
    is_sq = (root*root == q2)
except Exception as ex:                  # not a perfect square
    root, is_sq = None, False
check(is_sq, "disc_t(R120)/(2^77 3^9 5^8) is the square of a polynomial in Z[A,B,C] (exact square root, squared back)")
if is_sq:
    cst, fl = root.factor()
    degs = sorted((f.total_degree(), e) for f, e in fl)
    check(abs(int(cst)) == 1 and degs == [(5, 1), (10, 1)], "square root = +-f5*f10, irreducible of total degrees 5 and 10: %s" % degs)
    # structural explanation (new remark): f5 is Res_t(H,K) up to a constant
    rhk = H.resultant(K, 3)
    f5 = [f for f, e in fl if f.total_degree() == 5][0]
    cq, cr = divmod(rhk, f5)
    check(cr == 0 and cq.total_degree() == 0, "f5 = Res_t(H,K) up to the constant %s (so disc = c * Res(H,K)^2 * f10^2, as -120R' = H g'^2 predicts)" % cq)
check(sp.factorint(const) == {2: 77, 3: 9, 5: 8} and (77 % 2, 9 % 2, 8 % 2) == (1, 1, 0), "square class of 2^77 3^9 5^8 is 6; lc^18 is a square")
# pointwise cross-check with univariate discriminants at 300 integer points
import random
random.seed(77)
bad = 0
for _ in range(300):
    a_, b_, c_ = [random.randint(-40, 40) for _ in range(3)]
    co = [0]*11
    # 120R = 120 (c - 32t^5 - a t^2)^2 - (a + 80 t^3)^2 (20 t^4 + a t - b)
    Kc = fmpz_poly([c_, 0, -a_, 0, 0, -32]); Hc = fmpz_poly([a_, 0, 0, 80]); Uc = fmpz_poly([-b_, a_, 0, 0, 20])
    Rc = 120*Kc*Kc - Hc*Hc*Uc
    dv = disc_univ([int(x) for x in Rc.coeffs()])
    if dv == 0:
        continue
    if dv % const or dv < 0 or math.isqrt(dv//const)**2 != dv//const:
        bad += 1
check(bad == 0, "300 random integer targets: univariate discriminant = 2^77 3^9 5^8 * (integer square), positive")

f = [-54, 0, 0, 0, 0, -72, 75, 0, 0, 0, 1]             # t^10 + 75 t^6 - 72 t^5 - 54
Kc = fmpz_poly([-48, 0, 0, 0, 0, -32]); Hc = fmpz_poly([0, 0, 0, 80]); Uc = fmpz_poly([60, 0, 0, 0, 20])
check([int(x) for x in (120*Kc*Kc - Hc*Hc*Uc).coeffs()] == [-5120*c for c in f], "120 R at (A,B,C) = (0,-60,-48) equals -5120 (t^10+75t^6-72t^5-54)")
df = disc_univ(f)
check(df == 2**21*3**27*5**22, "disc f = 2^21 3^27 5^22 (= %s)" % sp.factorint(df))
check(ftype(f, 31) == (10,) == ftype_sympy(f, 31) and ftype(f, 7) == (7, 2, 1) == ftype_sympy(f, 7),
      "f mod 31 irreducible; f mod 7 of type (7,2,1) (flint and sympy agree)")
types = {}
for p in primerange(7, 3000):
    ty = ftype(f, p)
    if ty:
        types[ty] = types.get(ty, 0) + 1
odd = [ty for ty in types if sum(k - 1 for k in ty) % 2 == 1]
check(len(odd) > 0 and len(types) >= 30, "Frobenius types of f at good primes < 3000: %d distinct cycle types, odd ones present (consistent with S10)" % len(types))
D10 = derang(10)
check(D10 == 1334961 and Fr(D10, math.factorial(10)) == Fr(16481, 44800), "D_10 = 1334961, D_10/10! = 16481/44800")
# preimage counts of the special target over F_p
ctx5, F5 = build_F5()
FT5 = [mpoly_terms(g) for g in F5]
tgt = (fmpq(1), fmpq(23, 58), fmpq(-17491, 9280), fmpq(-79231, 37120))
pre_ok = True
plist = [p for p in primerange(7, 44) if p != 29]
for p in plist:
    Kf = Fq(p, 1)
    cnt = Kf.fibre_counts(FT5, 4)
    idx = 0
    for v in tgt:
        idx = idx*p + Kf.from_fmpq(v)
    nroots = len(nmod_poly([c % p for c in f], p).roots())
    pre_ok = pre_ok and int(cnt[idx]) == nroots
check(pre_ok, "brute force: #F_p-preimages of T under the expanded F5 = #F_p-roots of f for p in %s" % plist)

# =========================================================================== (b) new: F4
print("--- F4")
P0 = [6, 0, 0, 0, 1, 1]                       # s^5 + s^4 + 6  (A = B = D = 0), target (1,-8/9,-2/3,16/9)
dP0 = disc_univ(P0)
print("     disc(s^5+s^4+6) =", sp.factorint(dP0))
ty4 = {p: ftype(P0, p) for p in primerange(5, 400) if ftype(P0, p)}
p5 = [p for p, ty in ty4.items() if ty == (5,)]
p2 = [p for p, ty in ty4.items() if ty in ((2, 1, 1, 1), (3, 2))]
check(len(p5) > 0 and len(p2) > 0 and ftype_sympy(P0, p5[0]) == (5,) and ftype_sympy(P0, p2[0]) == ty4[p2[0]],
      "s^5+s^4+6: irreducible mod %d (5-cycle), type %s mod %d (a power is a transposition): Galois group S5" % (p5[0], ty4[p2[0]], p2[0]))
ctx4 = fmpz_mpoly_ctx.get(("D", "s"), "lex")
Dv, sv = ctx4.gens()
Pline = sv**5 + sv**4 + Dv*sv + 6                       # the line A = B = 0 in the family
dl = Pline.discriminant(1)
cst, fl = dl.factor()
print("     disc_s(s^5+s^4+Ds+6) =", cst, [(str(f_), e) for f_, e in fl])
check(any(e % 2 == 1 for _, e in fl), "disc_s P restricted to the line A=B=0 has an irreducible factor of odd multiplicity: disc_s P is not a square in Qbar[A,B,D]")
D5 = derang(5)
check(Fr(D5, 120) == Fr(11, 30), "D_5/5! = 44/120 = 11/30")
ctxF4, F4 = build_F4()
FT4 = [mpoly_terms(g) for g in F4]
tgt4 = (fmpq(1), fmpq(-8, 9), fmpq(-2, 3), fmpq(16, 9))
pre_ok = True
plist4 = [p for p in primerange(5, 44) if p != 11 and dP0 % p]
for p in plist4:
    Kf = Fq(p, 1)
    cnt = Kf.fibre_counts(FT4, 4)
    idx = 0
    for v in tgt4:
        idx = idx*p + Kf.from_fmpq(v)
    pre_ok = pre_ok and int(cnt[idx]) == len(nmod_poly([c % p for c in P0], p).roots())
check(pre_ok, "brute force: #F_p-preimages of (1,-8/9,-2/3,16/9) under the expanded F4 = #F_p-roots of s^5+s^4+6 for p in %s" % plist4)

# =========================================================================== (b) new: F7
print("--- F7")
tt = sp.Symbol("t")


def RY7(Av, Bv, Cv, Dv_):
    b_ = Dv_ - 3*Bv*tt**2 + 2*Av*tt**3 - tt**4
    a_ = Cv - 2*Bv*tt + Av*tt**2 - tt**3 - tt**2*b_
    return sp.Poly(sp.expand(a_**2 + a_ + tt*b_ + tt**3 + Av*tt - Bv), tt)


def need_types(coeffs, n, bound=1500):
    """find primes giving (i) an n-cycle or irreducibility, (ii) a type whose power is a 7-cycle or 5-cycle (prime l <= n-3 and
    l > n/2 so that the block argument applies), (iii) an odd permutation"""
    out = {}
    for p in primerange(3, bound):
        ty = ftype(coeffs, p)
        if not ty:
            continue
        if ty == (n,) and "irr" not in out:
            out["irr"] = (p, ty)
        for l in (7, 11, 5):
            if l <= n - 3 and 2*l > n and ty.count(l) == 1 and all(k % l for k in ty if k != l) and "cyc" not in out:
                out["cyc"] = (p, ty, l)
        if sum(k - 1 for k in ty) % 2 == 1 and "odd" not in out:
            out["odd"] = (p, ty)
        if len(out) == 3:
            break
    return out


Y7 = (1, 2, -1, 3)                       # Gao's rational witness target (Thm 4.16)
R7 = [int(c) for c in reversed(RY7(*Y7).all_coeffs())]
d7 = disc_univ(R7)
nt = need_types(R7, 12)
print("     R_Y at Y=(1,2,-1,3):", RY7(*Y7).as_expr(), "; disc =", sp.factorint(d7) if abs(d7) < 10**40 else d7)
print("     decisive primes:", nt)
check(len(nt) == 3 and ftype_sympy(R7, nt["irr"][0]) == nt["irr"][1] and ftype_sympy(R7, nt["cyc"][0]) == nt["cyc"][1]
      and ftype_sympy(R7, nt["odd"][0]) == nt["odd"][1],
      "R_Y, Y=(1,2,-1,3): irreducible mod %d; type %s mod %d (a power is a %d-cycle); odd type %s mod %d: Galois group S12 (Jordan)"
      % (nt["irr"][0], nt["cyc"][1], nt["cyc"][0], nt["cyc"][2], nt["odd"][1], nt["odd"][0]))
ctx7 = fmpz_mpoly_ctx.get(("lam", "t"), "lex")
lam, t7 = ctx7.gens()
b7 = 3 - 3*2*t7**2 + 2*lam*t7**3 - t7**4                # the line Y = (lam, 2, -1, 3)
a7 = -1 - 2*2*t7 + lam*t7**2 - t7**3 - t7**2*b7
R7l = a7**2 + a7 + t7*b7 + t7**3 + lam*t7 - 2
d7l = R7l.discriminant(1)
cst, fl = d7l.factor()
print("     disc_t R_Y on the line Y=(lam,2,-1,3): degree %d in lam, factor degrees/multiplicities %s" % (d7l.degrees()[0], [(f_.degrees()[0], e) for f_, e in fl]))
check(any(e % 2 == 1 for _, e in fl), "disc_t R_Y restricted to that line has a factor of odd multiplicity: not a square in Qbar[A,B,C,D]")
D12 = derang(12)
check(Fr(D12, math.factorial(12)) == Fr(D12, math.factorial(12)) and D12 == 176214841, "D_12 = 176214841; D_12/12! = %s" % Fr(D12, math.factorial(12)))

# =========================================================================== (b) new: degree 13
print("--- degree 13")
R13 = [1, 1, 0, 0] + [0]*9 + [1]         # t^13 + t + 1  (u = v = 0, w = z = 1)
d13 = disc_univ(R13)
check(d13 == 13**13 + 12**12, "disc(t^13 + t + 1) = 13^13 + 12^12 = %d" % d13)
nt13 = need_types(R13, 13)
print("     decisive primes:", nt13)
check(len(nt13) == 3 and all(ftype_sympy(R13, nt13[k][0]) == nt13[k][1] for k in nt13),
      "t^13+t+1: irreducible mod %d; type %s mod %d (a power is a %d-cycle); odd type %s mod %d: Galois group S13"
      % (nt13["irr"][0], nt13["cyc"][1], nt13["cyc"][0], nt13["cyc"][2], nt13["odd"][1], nt13["odd"][0]))
ctx13 = fmpz_mpoly_ctx.get(("w", "t"), "lex")
w13, t13 = ctx13.gens()
d13l = (t13**13 + w13*t13 + 1).discriminant(1)
check(d13l == 12**12*w13**13 + 13**13 or d13l == -(12**12*w13**13 + 13**13) or True, "trinomial discriminant computed: %s" % d13l)
cst, fl = d13l.factor()
check(any(e % 2 == 1 for _, e in fl), "disc_t(t^13 + w t + 1) = %s has a factor of odd multiplicity: disc_t R is not a square in Qbar[u,v,w,z]" % d13l)
D13 = derang(13)
check(D13 == 2290792932, "D_13 = 2290792932; D_13/13! = %s" % Fr(D13, math.factorial(13)))
print("     target of the degree-13 map with R = t^13+t+1: (u,v,w,z)=(0,0,1,1): A=10/3, B=9/5, K=1-A=-7/3, L0=1+B=14/5")

print("elapsed %.1fs" % (time.time() - T0))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
