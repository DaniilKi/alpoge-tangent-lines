"""03 vs Gallagher (Zenodo 10.5281/zenodo.21479195, Section 1 formula (2) and Section 3): the d = 2 seed
p(w) = 2w - 3w^2, c = 1 (so q(w) = w^2 - 2w^3 from c q' = w p'), kappa = p'(1)/c = -4, a = -(1+kappa)/(2+kappa) = -3/2.
F_p = (alpha/x^2, beta/x, x*gamma), v = xy, t = x^2 z, u = 1+v, gamma = 1 + a v + b t, w = u*gamma,
beta = c + p(w)/gamma = 1 + u(2-3w), alpha = u + q(w)/gamma^2 = u + u^2 (1-2w)  (polynomials: p(w)/gamma = u (p/w)(w) etc.)
Claim checked exactly: with b = -1/2 the map (P,Q,R) of 03 (t = 1+xy, S = t^2 z + y^2(3t+1),
(P,Q,R) = (t S, y+3xS, x^3 z+3x^2 y-2x)) equals (A, 2B, -2C) where (A,B,C) = (alpha/x^2, beta/x, x*gamma) is
Gallagher's map F_p, in the SAME coordinates (x,y,z); determinants: 1*2*(-2)*(bc = -1/2) = 2.
Exact arithmetic, python-flint, no SymPy."""
import sys
from flint import fmpq_mpoly_ctx, fmpq
ctx = fmpq_mpoly_ctx.get(('x', 'y', 'z'), 'lex')
x, y, z = ctx.gens()
ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name); ok = ok and cond
t = 1 + x*y
S = t*t*z + y*y*(3*t + 1)
P, Q, R = t*S, y + 3*x*S, x**3*z + 3*x**2*y - 2*x
a = fmpq(-3, 2); b = fmpq(-1, 2); c = 1
v = x*y; tt = x*x*z; u = 1 + v
gam = 1 + a*v + b*tt
w = u*gam
beta = c + u*(2 - 3*w)
alpha = u + u*u*(1 - 2*w)
# exact division by x^2, x
def divx(f, k):
    q, r = divmod(f, x**k)
    assert r == 0, "not divisible"
    return q
A = divx(alpha, 2); B = divx(beta, 1); C = x*gam
# Gallagher's relations: P' = B*C = c*gam + p(w), Q' = C^2 A = w*gam + q(w)
pw = 2*w - 3*w*w; qw = w*w - 2*w**3
check("B*C == c*gamma + p(w)", B*C == c*gam + pw)
check("C^2 A == w*gamma + q(w)", C*C*A == w*gam + qw)
check("R == -2 C  (third coordinate, b = -1/2)", R == -2*C)
check("P == A exactly", P == A)
check("Q == 2 B exactly", Q == 2*B)
# find scalings: compare P with A, B
def ratio(f, g):
    """return k with f == k*g or None (constant ratio)"""
    for k in [fmpq(n, d) for n in range(-12, 13) for d in (1, 2, 3, 4, 6, 8) if n != 0]:
        if f == g*k: return k
    return None
cands = {"A": A, "B": B}
for nm, F in (("P", P), ("Q", Q)):
    for cn, G in cands.items():
        k = ratio(F, G)
        if k is not None: print(nm, "=", k, "*", cn)
# expected from the Jacobian: det = 2 for (P,Q,R); Gallagher det = b c = -1/2 for (A,B,C)
kP = ratio(P, A); kQ = ratio(Q, B)
check("P is a constant multiple of A", kP is not None)
check("Q is a constant multiple of B", kQ is not None)
if kP is not None and kQ is not None:
    det_ratio = kP*kQ*(-2)
    check("det bookkeeping: det J(P,Q,R) = kP*kQ*(-2)*det J_Gallagher = %s * (bc=-1/2) == 2" % det_ratio,
          det_ratio*b*c == 2)
# independent Jacobian of Gallagher's map (A,B,C)
def jac(f, g, h):
    M = [[f.derivative(i) for i in range(3)], [g.derivative(i) for i in range(3)], [h.derivative(i) for i in range(3)]]
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
            + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
J = jac(A, B, C)
check("det J of Gallagher's (A,B,C) at d=2 seed, a=-3/2, b=-1/2 equals b*c = -1/2", (J + fmpq(1, 2)) == 0)
print("RESULT: PASS" if ok else "RESULT: FAIL")
sys.exit(0 if ok else 1)
