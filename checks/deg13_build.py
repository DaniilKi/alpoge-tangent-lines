"""Build the degree-13 member of Gao's curve-type family (Thm 4.11, n=5, c=1) with the free potential
G2 = f(t) + t e + l, f = t^13 - 10 t^3 + 9 t^2, in the transverse coordinates (t,e,l), e = a + t^3 + t^2 b, l = b + t^4.
The stage is constructed here by the weight-by-weight recipe described in Gao Sec. 4.5 (no number taken from the workspace)."""
import sympy as sp
from sympy import Rational as Q

t, e, l, gm = sp.symbols("t e l gm")
h, k, m, ga = sp.symbols("h k m ga")
X, y, z1, z2, z3, x = sp.symbols("X y z1 z2 z3 x")
v1, v2, v3, v4 = sp.symbols("v1 v2 v3 v4")
f13 = t**13 - 10*t**3 + 9*t**2


def build():
    G2 = f13 + t*e + l
    G3 = 2*t*G2 + e
    G4 = 3*t**2*G2 + l
    J = sp.Matrix([G2, G3, G4]).jacobian([t, e, l])
    X1 = sp.expand(-J.det())
    Xs = [X1, G2 + t*X1, G3 + t**2*X1, G4 + t**3*X1]
    Sw = [sp.expand(Xs[i] + gm*t**i) for i in range(4)]
    sub = {t: ga*h, e: ga**3*k, l: ga**4*m, gm: ga}
    E = []
    for i in range(4):
        q = sp.cancel(sp.expand(Sw[i].subs(sub, simultaneous=True))/ga**(i + 1))
        assert sp.denom(sp.together(q)) == 1
        E.append(sp.expand(q))
    return X1, Sw, E


X1, Sw, E = build()
th = [ga, h, k, m]
theta0 = {ga: 1, h: 1, k: 0, m: 0}
if __name__ == "__main__":
    print("X1 =", X1)
    print("E(theta0) =", [ei.subs(theta0) for ei in E])
    M = sp.Matrix(E).jacobian(th).subs(theta0)
    print("dE at theta0 =", M.tolist(), " det =", M.det())
