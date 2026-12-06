"""03: independent count of fibre sizes.  F is etale (Jacobian 2), so for a target v the algebra
Q[x,y,z]/(F-v) is reduced and its Q-dimension equals the number of complex preimages.
We compute dim by a Groebner basis (SymPy, grevlex) and count standard monomials, and compare with the
claim of the note: #fibre = (number of simple roots of H(v)=s v^3+2v^2-q v+2p) + [s=0].
(Different method from the note: no use of the (u,v,R) coordinates.)"""
import itertools, sys
import sympy as sp
x, y, z = sp.symbols('x y z')
t = 1 + x*y
S = t**2*z + y**2*(3*t + 1)
F = [t*S, y + 3*x*S, x**3*z + 3*x**2*y - 2*x]
vv = sp.symbols('v')
def claim(p, q, s):
    """Number of simple roots of H plus one if s == 0."""
    H = s*vv**3 + 2*vv**2 - q*vv + 2*p
    nsimple = sum(sp.degree(f, vv) for f, m in sp.sqf_list(H, vv)[1] if m == 1)
    return nsimple + (1 if s == 0 else 0)
def standard_count(p, q, s, bound=30):
    G = sp.groebner([F[0] - p, F[1] - q, F[2] - s], x, y, z, order='grevlex', domain='QQ')
    if len(G.exprs) == 1 and sp.simplify(G.exprs[0]) == 1:
        return 0
    lms = [sp.Poly(g, x, y, z).monoms(order='grevlex')[0] for g in G.exprs]
    def divisible(m):
        return any(all(m[i] >= l[i] for i in range(3)) for l in lms)
    # zero-dimensional check: each variable has a pure power leading monomial
    for i in range(3):
        if not any(all((l[j] == 0) for j in range(3) if j != i) and l[i] > 0 for l in lms):
            return None
    cnt = 0
    for e in itertools.product(range(bound), repeat=3):
        if not divisible(e):
            cnt += 1
    return cnt
R = sp.Rational
targets = [
    (0, 1, 0), (1, 0, 1), (1, 4, 0), (2, 0, 1), (0, 0, 1), (1, 1, 1), (0, 4, 0), (4, 4, 0), (1, 8, 0),
    (R(1, 3), 2, R(-2, 3)),               # Gamma, a=1: expected 0
    (R(4, 3), 4, R(-1, 3)),               # Gamma, a=2: expected 0
    (R(1, 12), 1, R(-4, 3)),              # Gamma, a=1/2
    (R(1, 3), 2, R(2, 3)),                # near Gamma, not on it
    (R(16, 27), 0, 1),                    # s=1 and a double root?  see claim
]
import random
random.seed(1)
for _ in range(6):
    targets.append((R(random.randint(-6, 6), random.choice([1, 2, 3])), R(random.randint(-6, 6), random.choice([1, 2])), R(random.choice([-2, -1, 1, 2, 3]), random.choice([1, 2]))))
# targets with a double root (discriminant zero but not Gamma): choose r, s; p = s r^3 + r^2, q = 3 s r^2 + 4 r
for r_, s_ in [(1, 1), (2, -1), (R(1, 2), 3), (-1, 2)]:
    targets.append((s_*r_**3 + r_**2, 3*s_*r_**2 + 4*r_, s_))
ok = True
for tg in targets:
    c = claim(*tg)
    d = standard_count(*tg)
    st = "PASS" if c == d else "FAIL"
    if c != d: ok = False
    print(st, "target", tuple(str(a) for a in tg), "claimed", c, "groebner-dimension", d, flush=True)
print("RESULT: PASS" if ok else "RESULT: FAIL")
sys.exit(0 if ok else 1)
