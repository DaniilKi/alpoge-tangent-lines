"""Independent check of the F5 counterexample to Machina Proposition 2.1 (fibre <-> SET of roots w1 of R_Y with gamma != 0).
Map data typed from Machina, literature/recent-ai/machina-keller.txt lines 219-262 (stage and swept surface of F5).
Parse validated against Machina's own A, B, Gamma (Theorem 5.4) and the leading coefficients of R(w1;Y) (eq. (2)),
and det J(F5) = 160/29 (Prop. 7.2) at random rational points.
Target v = (1, 51/116, 0, 0) (C0 = 1, so Y = (51/116, 0, 0)).
"""
import sys, random
import sympy as sp
R = sp.Rational
w1, w2, g, Y1, Y2, Y3 = sp.symbols('w1 w2 gamma Y1 Y2 Y3')
X1 = R(160,29)*w1**3 - R(60,29)*w1**2 - R(240,29)*w1*w2 + R(51,29)*w1 + R(60,29)*w2
X2 = R(60,29)*w1**4 - R(20,29)*w1**3 - R(120,29)*w2**2 + R(51,29)*w2
X3 = (-R(48,29)*w1**5 + R(15,29)*w1**4 + R(240,29)*w1**3*w2 - R(17,29)*w1**3 - R(60,29)*w1**2*w2
      - R(240,29)*w1*w2**2 + R(51,29)*w1*w2 + R(30,29)*w2**2)
FAIL = []
def check(c, m):
    print(('ok   ' if c else 'FAIL ') + m)
    if not c: FAIL.append(m)

def eqs(Y):
    gam = Y[0] - X1
    E2 = sp.expand(X2 + gam*w1 - Y[1])
    E3 = sp.expand(X3 + gam*w2 - Y[2])
    return gam, E2, E3

# --- parse validation
Ys = (R(23,58), R(1709,9280), R(1409,37120))
gam, E2, E3 = eqs(Ys)
A = (-32000*w1**4 + 76800*w1**2*w2 + 12800*w1**3 - 38400*w2**2 - 19200*w1*w2 - 16320*w1**2 + 16320*w2 + 3680*w1 - 1709)
Bm = (-61440*w1**5 + 102400*w1**3*w2 + 19200*w1**4 - 21760*w1**3 - 38400*w2**2 + 14720*w2 - 1409)
Gm = 23 - 2*(160*w1**3 - 60*w1**2 - 240*w1*w2 + 51*w1 + 60*w2)
check(sp.simplify(A/E2).is_number and sp.simplify(Bm/E3).is_number and sp.simplify(Gm/gam).is_number,
      'parse: E2, E3, gamma at Y* proportional to Machina A, B, Gamma (ratios %s, %s, %s)' % (sp.simplify(A/E2), sp.simplify(Bm/E3), sp.simplify(Gm/gam)))
gam, E2, E3 = eqs((Y1, Y2, Y3))
Rg = sp.Poly(sp.resultant(E2, E3, w2), w1)
lc = Rg.LC()
top = [sp.expand(c * 20480 / lc) for c in Rg.all_coeffs()[:5]]
check(Rg.degree() == 10 and top[:3] == [20480, -51200, 57600] and sp.expand(top[3] - (222720*Y1 - 126720)) == 0,
      'parse: w2-resultant degree 10, normalised top coefficients %s match Machina (2)' % top[:4])
# --- full map F5 and Jacobian at random points
x, y, z, t = sp.symbols('x y z t')
v1, v2, v3 = x*y, x**2*z, x**3*t
G = 1 + R(20,29)*v1
u1 = 1 - R(49,29)*v1 + 8*v2
u2 = 1 - R(69,29)*v1 + 9*v2 + v3 + R(4197,1682)*v1**2
W1, W2, C = G*u1, G**2*u2, G*x
sub = {w1: W1, w2: W2}
S1 = X1.subs(sub) + G
S2 = X2.subs(sub) + G*W1
S3 = X3.subs(sub) + G*W2
F = [C, S1/C, S2/C**2, S3/C**3]
J = sp.Matrix([[sp.diff(f, var) for var in (x, y, z, t)] for f in F])
random.seed(1)
dets = []
for _ in range(3):
    pt = {x: R(random.randint(1, 9), random.randint(1, 9)), y: R(random.randint(-9, 9), 7), z: R(random.randint(-9, 9), 5), t: R(random.randint(-9, 9), 3)}
    dets.append(sp.nsimplify(J.subs(pt).det()))
check(all(d_ == R(160, 29) for d_ in dets), 'parse: det J(F5) = 160/29 at 3 random rational points: %s' % dets)
# --- the target
Yt = (R(51,116), 0, 0)
gam, E2, E3 = eqs(Yt)
Rt = sp.Poly(sp.resultant(E2, E3, w2), w1)
fl = sp.factor_list(Rt.as_expr())
print('R_Y(w1) at Y=(51/116,0,0): degree', Rt.degree(), ' factor list (deg, mult):', [(sp.degree(f, w1), e) for f, e in fl[1]])
sq = sp.sqf_list(Rt.as_expr())
distinct = sum(sp.degree(f, w1) for f, e in sq[1])
check(Rt.degree() == 10 and distinct == 9 and any(sp.expand(f - w1) == 0 and e == 2 for f, e in sq[1]),
      'R_Y has 9 distinct roots: w1=0 double, 8 simple')
# separating projection Z = w1 + w2
Z = sp.symbols('Z')
Rz = sp.Poly(sp.resultant(E2.subs(w2, Z - w1), E3.subs(w2, Z - w1), w1), Z)
sqz = sp.sqf_list(Rz.as_expr())
check(Rz.degree() == 10 and all(e == 1 for f, e in sqz[1]), 'projection w1+w2: resultant degree %d, squarefree -> 10 distinct solutions (w1,w2)' % Rz.degree())
# gamma never zero on the solutions
GB = sp.groebner([E2, E3, gam], w1, w2, order='lex')
check(list(GB.exprs) == [1], 'E2 = E3 = gamma = 0 has no solution (Groebner basis {1}) -> all 10 solutions have gamma != 0')
GB2 = sp.groebner([E2, E3], w1, w2, order='grevlex')
# quotient dimension
lm = [sp.Poly(p_, w1, w2).monoms(order='grevlex')[0] for p_ in GB2.exprs]
std = [(i, j) for i in range(12) for j in range(12) if not any(i >= a and j >= b for a, b in lm)]
check(len(std) == 10, 'dim Q[w1,w2]/(E2,E3) = %d' % len(std))
# the two w1 = 0 points and their physical lifts
pts = []
for w2v in sp.solve(E2.subs(w1, 0), w2):
    if sp.simplify(E3.subs({w1: 0, w2: w2v})) == 0:
        pts.append((0, w2v, gam.subs({w1: 0, w2: w2v})))
print('sweep solutions with w1 = 0 (w1, w2, gamma):', pts)
check(len(pts) == 2 and all(p_[2] != 0 for p_ in pts), 'two distinct solutions over w1 = 0, both gamma != 0')
lifts = []
for (a1, a2, gv) in pts:
    xv = 1 / gv
    v1v = (gv - 1) * R(29, 20)
    u1v = a1 / gv
    v2v = (u1v - 1 + R(49, 29) * v1v) / 8
    u2v = a2 / gv**2
    v3v = u2v - 1 + R(69, 29) * v1v - 9 * v2v - R(4197, 1682) * v1v**2
    P = {x: xv, y: v1v / xv, z: v2v / xv**2, t: v3v / xv**3}
    val = [sp.nsimplify(sp.simplify(f.subs(P))) for f in F]
    lifts.append((P, val))
    print('  physical point', {str(k_): v_ for k_, v_ in P.items()}, ' F5 =', val)
check(all(v_ == [1, R(51, 116), 0, 0] for _, v_ in lifts) and lifts[0][0] != lifts[1][0],
      'both lifts are distinct physical points with F5 = (1, 51/116, 0, 0)')
print('Conclusion: the fibre has 10 points, the set of roots w1 of R_Y with gamma != 0 has 9 elements.')
print('PASS' if not FAIL else 'FAIL %d' % len(FAIL)); sys.exit(0 if not FAIL else 1)
