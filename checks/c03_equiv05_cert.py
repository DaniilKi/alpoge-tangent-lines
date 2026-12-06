"""03: relations to (a) the original certificate (Alpoge-Fable, Paper I) and (b) the d=3 member of
the integer family of paper 05.  Exact arithmetic (python-flint fmpq_mpoly, no SymPy).
(a) certificate: F1 = u^3 z + y^2 u (4+3s), F2 = y + 3 x u^2 z + 3 x y^2 (4+3s), F3 = 2x - 3x^2 y - x^3 z,
    s = x y, u = 1+s.  Claim: (P,Q,R) = (F1, F2, -F3).
(b) 05 with d=3 (b=2, c=1, k=1, m=2, gamma=1):  t=1+2XY, A=1+X(XZ-3Y), R05 = X A,
    P05 = (2 A t^3 - t - t^2)/(2 X^2), Q05 = (3 A t^2 - 2 t - 1)/X.
    Claim: with (X,Y,Z) = (x/2, y, -2z):  P05 = -2 P,  Q05 = -Q,  R05 = -R/4.
    Hence F = D_target o F05 o D_source with D_source = diag(2, 1, -1/2) (x = 2X, y = Y, z = -Z/2)
    and D_target = diag(-1/2, -1, -4); determinants: (-1/2)(-1)(-4) * 1 * (2*1*(-1/2)) ... see below."""
import sys
from flint import fmpq_mpoly_ctx, fmpq
ctx = fmpq_mpoly_ctx.get(('x', 'y', 'z'), 'lex')
x, y, z = ctx.gens()
ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name); ok = ok and cond
# ours
t = 1 + x*y
S = t*t*z + y*y*(3*t + 1)
P, Q, R = t*S, y + 3*x*S, x**3*z + 3*x**2*y - 2*x
# (a) certificate
s = x*y; u = 1 + s
F1 = u**3*z + y*y*u*(4 + 3*s)
F2 = y + 3*x*u*u*z + 3*x*y*y*(4 + 3*s)
F3 = 2*x - 3*x*x*y - x**3*z
check("(a) P == F1, Q == F2, R == -F3", P == F1 and Q == F2 and R == -F3)
# (b) 05 d=3 at (X,Y,Z) = (x/2, y, -2z)
X = x*fmpq(1, 2); Y = y; Z = -2*z
A = 1 + X*(X*Z - 3*Y)
T = 1 + 2*X*Y
N_P = 2*A*T**3 - T - T*T          # = 2 X^2 P05
N_Q = 3*A*T*T - 2*T - 1           # = X Q05
R05 = X*A
check("(b) numerator of P05 equals 2 X^2 (-2 P) = -x^2 P", N_P == -(x*x)*P)
check("(b) numerator of Q05 equals X (-Q) = -(x/2) Q", N_Q == -(x*fmpq(1, 2))*Q)
check("(b) R05 == -R/4", R05 == -R*fmpq(1, 4))
# Jacobian of the substitution: d(x,y,z)->(X,Y,Z) = diag(1/2,1,-2), det = -1; target scaling diag(-1/2,-1,-4)
# F = D o F05 o S with det(D) = -2, det(S)= -1, det J05 = 1  =>  det J_F = 2
print("determinant bookkeeping: det(D_target)=(-1/2)(-1)(-4) = %s, det(D_source)= (1/2)(1)(-2) = %s, det J05 = 1, product = %s"
      % (fmpq(-1, 2)*(-1)*(-4), fmpq(1, 2)*1*(-2), fmpq(-1, 2)*(-1)*(-4)*fmpq(1, 2)*1*(-2)))
check("product of determinants is 2", fmpq(-1, 2)*(-1)*(-4)*fmpq(1, 2)*1*(-2) == 2)
print("RESULT: PASS" if ok else "RESULT: FAIL")
sys.exit(0 if ok else 1)
