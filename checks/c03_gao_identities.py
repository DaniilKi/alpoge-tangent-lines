"""03: the identities of Gao (arXiv:2608.00222 v2, Theorem A.1 and its proof) checked in exact arithmetic, and their
translation to the note's coordinates (p,q,s) = (v1, v2, -v3).
Gao's F = (f1,f2,f3) (Alpoge's order):  f1 = (1+xy)^3 z + y^2 (1+xy)(4+3xy), f2 = y + 3x(1+xy)^2 z + 3 x y^2 (4+3xy),
f3 = 2x - 3x^2 y - x^3 z.   c3(v) = 27 v1^2 v3^2 - 18 v1 v2 v3 + 16 v1 + v2^3 v3 - v2^2,  a2(v) = dc3/dv1,
h1(x;v) = c3(v) x^3 + (4 - 3 v2 v3) x - 2 v3.   Claims:
 (1) h1(x; F(x,y,z)) = 0  (graph relation);  (2) disc_x(h1) = -c3 a2^2;  (3) E(v2 v3, v1 v3^2) = v3^2 c3 with
 E(X,Y) = X^3 - X^2 - 18 X Y + 16 Y + 27 Y^2;  (4) a2^2 - 4 (4-3 v2 v3)^3 = 108 v3^2 c3;
 (5) in the note's coordinates: disc_v( s v^3 + 2 v^2 - q v + 2 p ) = -4 c3(p, q, -s)  [so Delta = 0 is c3 = 0];
 (6) the curve C = {(4/27 t^-2, 4/3 t^-1, t)} satisfies c3 = 0 and {27 p s^2 = 4, 3 q s = -4} is C in note coordinates."""
import sympy as sp, sys
x, y, z, v1, v2, v3, vv, tt, p, q, s = sp.symbols('x y z v1 v2 v3 vv tt p q s')
f1 = (1 + x*y)**3*z + y**2*(1 + x*y)*(4 + 3*x*y)
f2 = y + 3*x*(1 + x*y)**2*z + 3*x*y**2*(4 + 3*x*y)
f3 = 2*x - 3*x**2*y - x**3*z
c3 = lambda a, b, c: 27*a**2*c**2 - 18*a*b*c + 16*a + b**3*c - b**2
a2 = sp.diff(c3(v1, v2, v3), v1)
h1 = c3(v1, v2, v3)*x**3 + (4 - 3*v2*v3)*x - 2*v3
ok = True
def check(name, c):
    global ok
    print(("PASS " if c else "FAIL ") + name); ok = ok and bool(c)
check("(1) h1(x; F(x,y,z)) = 0", sp.expand(h1.subs({v1: f1, v2: f2, v3: f3})) == 0)
check("(2) disc_x(h1) = -c3 a2^2", sp.expand(sp.discriminant(h1, x) + c3(v1, v2, v3)*a2**2) == 0)
E = lambda X, Y: X**3 - X**2 - 18*X*Y + 16*Y + 27*Y**2
check("(3) E(v2 v3, v1 v3^2) = v3^2 c3", sp.expand(E(v2*v3, v1*v3**2) - v3**2*c3(v1, v2, v3)) == 0)
check("(4) a2^2 - 4(4-3 v2 v3)^3 = 108 v3^2 c3", sp.expand(a2**2 - 4*(4 - 3*v2*v3)**3 - 108*v3**2*c3(v1, v2, v3)) == 0)
Hn = s*vv**3 + 2*vv**2 - q*vv + 2*p
check("(5) disc_v(s v^3+2v^2-q v+2p) = -4 c3(p,q,-s)", sp.expand(sp.discriminant(Hn, vv) + 4*c3(p, q, -s)) == 0)
check("(6a) c3 vanishes on C", sp.simplify(c3(sp.Rational(4, 27)/tt**2, sp.Rational(4, 3)/tt, tt)) == 0)
a = sp.symbols('a')
check("(6b) note's Gamma parametrisation (a^2/3, 2a, -2/(3a)) satisfies 27 p s^2 = 4 and 3 q s = -4",
      sp.simplify(27*(a**2/3)*(-2/(3*a))**2 - 4) == 0 and sp.simplify(3*(2*a)*(-2/(3*a)) + 4) == 0)
check("(6c) with t = -s = 2/(3a): Gao's C point (4/27 t^-2, 4/3 t^-1) equals (a^2/3, 2a)",
      sp.simplify(sp.Rational(4, 27)/(2/(3*a))**2 - a**2/3) == 0 and sp.simplify(sp.Rational(4, 3)/(2/(3*a)) - 2*a) == 0)
print("RESULT: PASS" if ok else "RESULT: FAIL"); sys.exit(0 if ok else 1)
