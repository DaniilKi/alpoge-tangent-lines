"""Check that the F7 data transcribed from Gao v2 (p.29) gives a polynomial Keller map:
x^i | E_i o stage at random (y,z1,z2,z3) and Jacobian = 119377 at random rational points."""
import sys, random
import sympy as sp
from sympy import Rational as Q
from gao_maps import *
(t, a, b, g), S = F7_sweep()
ga, u1, u2, u3 = sp.symbols("ga u1 u2 u3")
sub = {t: ga*u1, a: ga**3*u2, b: ga**4*u3, g: ga}
E = []
for i in range(4):
    e = sp.expand(S[i].subs(sub, simultaneous=True))
    q = sp.cancel(e/ga**(i+1))
    assert sp.denom(sp.together(q)) == 1, "E_i not polynomial"
    E.append(sp.expand(q))
print("E_i polynomial; term counts", [len(sp.Poly(e, ga, u1, u2, u3).terms()) for e in E])
print("E_i(1,1,0,-1) =", [e.subs({ga:1,u1:1,u2:0,u3:-1}) for e in E])
v1,v2,v3,v4 = sp.symbols("v1:5")
gam, U1, U2, U3 = F7_stage(v1, v2, v3, v4)
Ev = [e.subs({ga: gam, u1: U1, u2: U2, u3: U3}, simultaneous=True) for e in E]
random.seed(1)
for trial in range(4):
    vals = {y: Q(random.randint(-9,9), random.randint(1,5)), z1: Q(random.randint(-9,9),random.randint(1,5)),
            z2: Q(random.randint(-9,9),random.randint(1,5)), z3: Q(random.randint(-9,9),random.randint(1,5))}
    sv = {v1: x*vals[y], v2: x**2*vals[z1], v3: x**3*vals[z2], v4: x**4*vals[z3]}
    for i in range(4):
        P = sp.Poly(sp.expand(Ev[i].subs(sv, simultaneous=True)), x)
        low = min(m[0] for m in P.monoms())
        assert low >= i+1, (i, low)   # E_{i} is S_{i+1}/gamma^{i+1}: needs x^{i+1}
print("divisibility x^(i+1) | E_i o stage verified at 4 random (y,z) points")
# Jacobian via chain rule on the unexpanded composition
Fx = [gam*x] + [Ev[i]/x**(i+1) for i in range(4)]
Fx = [f.subs({v1: x*y, v2: x**2*z1, v3: x**3*z2, v4: x**4*z3}, simultaneous=True) for f in Fx]
for trial in range(3):
    pt = {x: Q(random.randint(1,9), random.randint(1,4)), y: Q(random.randint(-5,5),3), z1: Q(random.randint(-5,5),2),
          z2: Q(random.randint(-5,5),3), z3: Q(random.randint(-5,5),2)}
    M = sp.Matrix([[sp.diff(f, w).subs(pt) for w in (x,y,z1,z2,z3)] for f in Fx])
    d = M.det()
    print("Jacobian at random point:", d)
    assert d == 119377
print("PASS")
