"""03: second, independent implementation (python-flint multivariate polynomials over Z,
no SymPy) of the explicit facts about Alpoge's map in the +2 convention.
Checks: Jacobian determinant = 2; the three collision points; the polynomial identity
x^3 S - t^2 R = x (t+1); the identities behind the (u,v,R) form after clearing denominators;
and, in the target ring, the two cubic identities."""
import sys
from fractions import Fraction
from flint import fmpz_mpoly_ctx, fmpq_mpoly_ctx

print("parameters: ring Z[x,y,z] (python-flint %s), F=(P,Q,R) with t=1+xy, S=t^2 z+y^2(3t+1)" % __import__('flint').__version__)
ctx = fmpz_mpoly_ctx.get(('x', 'y', 'z'), 'lex')
x, y, z = ctx.gens()
one = ctx.from_dict({(0, 0, 0): 1})
t = 1 + x*y
S = t*t*z + y*y*(3*t + 1)
P = t*S
Q = y + 3*x*S
R = x**3*z + 3*x**2*y - 2*x
F = [P, Q, R]
J = [[f.derivative(i) for i in range(3)] for f in F]
det = (J[0][0]*(J[1][1]*J[2][2] - J[1][2]*J[2][1])
       - J[0][1]*(J[1][0]*J[2][2] - J[1][2]*J[2][0])
       + J[0][2]*(J[1][0]*J[2][1] - J[1][1]*J[2][0]))
ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond
check("det Jacobian == 2", det == 2*one)
# collision: evaluate with Fractions via to_dict
def ev(f, pt):
    s = Fraction(0)
    for mon, c in f.to_dict().items():
        term = Fraction(int(c))
        for e, v in zip(mon, pt):
            term *= Fraction(v)**int(e)
        s += term
    return s
pts = [(0, 1, -4), (-2, 1, 2), (2, Fraction(-1, 2), Fraction(5, 4))]
vals = [tuple(ev(f, p) for f in F) for p in pts]
check("F(0,1,-4) = F(-2,1,2) = F(2,-1/2,5/4) = (0,1,0)", all(v == (0, 1, 0) for v in vals))
check("the three points are distinct", len(set(pts)) == 3)
check("x^3 S - t^2 R == x(t+1)", x**3*S - t*t*R == x*(t + 1))
# (P,Q) in (u,v,R) form, cleared of denominators with x*u = 1, v = u + y, i.e. x v = t:
#   x^3 P = (x v)^2 ... verify: x^2 P = t(t+1) + t^3 R/x  -> check  x^3 P == t*(t+1)*x + t^3 * R
check("x^3 P == x t (t+1) + t^3 R", x**3*P == x*t*(t + 1) + t**3*R)
check("x^2 Q == x^2 y + 3 x (t+1) + 3 t^2 R", x**2*Q == x*x*y + 3*x*(t + 1) + 3*t*t*R)
# cubic identity: with v = t/x, u = 1/x:  R v^3 + 2 v^2 - Q v + 2 P = 0  -> multiply by x^3
check("R t^3 + 2 x t^2 - Q x^2 t + 2 x^3 P == 0", R*t**3 + 2*x*t*t - Q*x*x*t + 2*x**3*P == 0*one)
# derivative of the cubic in v:  3 R v^2 + 4 v - Q = -2u  -> multiply by x^2: 3 R t^2 + 4 x t - Q x^2 + 2 x == 0
check("3 R t^2 + 4 x t - x^2 Q + 2x == 0", 3*R*t*t + 4*x*t - x*x*Q + 2*x == 0*one)
# the x=0 chart: F(0,y,z) = (z+4y^2, y, 0)
sub0 = [f.subs({'x': 0}) if hasattr(f, 'subs') else None for f in F]
check("F(0,y,z) = (z+4y^2, y, 0)", sub0[0] == z + 4*y*y and sub0[1] == y and sub0[2].is_zero())
print("RESULT: PASS" if ok else "RESULT: FAIL")
sys.exit(0 if ok else 1)
