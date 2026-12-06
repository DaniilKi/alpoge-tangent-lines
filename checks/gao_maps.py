"""Gao's maps F4, F5, F7 rebuilt from the compact data printed in arXiv 2608.00222v2
(Sec. 7.1 for F4, Sec. 8 for F5, Thm 4.11 / 4.16 and Sec. 10 for F7).  Exact (sympy, rationals).
Nothing here is taken from the workspace checkers."""
import sympy as sp
from sympy import Rational as Q

x, y, z, t_, z1, z2, z3 = sp.symbols("x y z t z1 z2 z3")

def F4_sweep():
    s, a, g = sp.symbols("s a g")
    A = sp.Matrix([s/3 - 4*s**2/3, 2*s**2/3 - 8*s**3/9, 2*s + 7*s**3/9 - 2*s**4/3])
    B = sp.Matrix([s**2 - 1, s**3, s**4 + s**2 + 2])
    D = sp.Matrix([1, s, s**2])
    S = A + a*B + g*D
    return (s, a, g), S

def F4_map():
    (s, a, g), S = F4_sweep()
    gam = 1 + x*y + x**2*t_
    u1 = 1 + x*z
    u2 = -Q(7, 9) + Q(22, 9)*x*y + Q(8, 3)*x*z
    sub = {s: gam*u1, a: gam*u2, g: gam}
    Sx = [sp.expand(e.subs(sub, simultaneous=True)) for e in S]
    C = sp.expand(gam*x)
    out = [C, sp.cancel(Sx[0]/C), sp.cancel(Sx[1]/C**2), sp.cancel(Sx[2]/C)]
    return [sp.expand(o) for o in out]

def F5_sweep():
    t, a, g = sp.symbols("t a g")
    X1 = (160*t**3 - 60*t**2 - 240*t*a + 51*t + 60*a)/29
    X2 = (60*t**4 - 20*t**3 - 120*a**2 + 51*a)/29
    X3 = (-48*t**5 + 15*t**4 + 240*t**3*a - 17*t**3 - 60*t**2*a - 240*t*a**2 + 51*t*a + 30*a**2)/29
    S = sp.Matrix([X1 + g, X2 + g*t, X3 + g*a])
    return (t, a, g), S

def F5_map():
    (t, a, g), S = F5_sweep()
    v1, v2, v3 = x*y, x**2*z, x**3*t_
    gam = 1 + Q(20, 29)*v1
    u1 = 1 - Q(49, 29)*v1 + 8*v2
    u2 = 1 - Q(69, 29)*v1 + 9*v2 + v3 + Q(4197, 1682)*v1**2
    sub = {t: gam*u1, a: gam**2*u2, g: gam}
    Sx = [sp.expand(e.subs(sub, simultaneous=True)) for e in S]
    C = sp.expand(gam*x)
    out = [C, sp.cancel(Sx[0]/C), sp.cancel(Sx[1]/C**2), sp.cancel(Sx[2]/C**3)]
    return [sp.expand(o) for o in out]

def F7_sweep():
    """Curve-type data, Thm 4.11 with n=5, c=1 (Gao p.29)."""
    t, a, b, g = sp.symbols("t a b g")
    H3 = a + t**3 + t**2*b
    H4 = b + t**4
    G2 = a**2 + a + t*b + t**3
    G3 = 2*t*G2 + H3
    G4 = 3*t**2*G2 + H4
    J = sp.Matrix([G2, G3, G4]).jacobian([t, a, b])
    X1 = sp.expand(-J.det())
    X = [X1, G2 + t*X1, G3 + t**2*X1, G4 + t**3*X1]
    Delta = [1, t, t**2, t**3]
    S = sp.Matrix([X[i] + g*Delta[i] for i in range(4)])
    return (t, a, b, g), S

def F7_stage(v1, v2, v3, v4):
    """Stage as printed on p.29 of Gao v2 (base point (gamma,u1,u2,u3)=(1,1,0,-1))."""
    gam = 1 - 61*v1 + 9012*v1**2 + Q(238, 19)*v1*v2 - Q(35823670, 19)*v1**3 + 8*v3 + v4
    u1 = 1 + 59*v1 + v2 - 5178*v1**2 + 19*v3
    u2 = -7*v1 - 27*v2
    u3 = -1 - 234*v1 - 5*v2
    return gam, u1, u2, u3
