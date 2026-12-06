"""03, Gao's graph relation h1(x; F) = 0 as a certificate for Lean (round 2).
Atoms x, y, S, R (S = t^2 z + y^2(3t+1), R = x^3 z + 3x^2 y - 2x, t = 1+xy).  v1 = t S, v2 = y + 3 x S, v3 = -R.
E = c3(v1,v2,v3) x^3 + (4 - 3 v2 v3) x - 2 v3,  G = x^3 S - t^2 R - x (t+1)  (tangent identity).
Claim: E = K * G with K a polynomial with integer coefficients.  Prints K (as Lean text) and checks E == K*G exactly.
Exact arithmetic with python-flint."""
import sys
from flint import fmpz_mpoly_ctx
ctx = fmpz_mpoly_ctx.get(('S', 'R', 'x', 'y'), 'lex')
S, R, x, y = ctx.gens()
t = 1 + x*y
v1, v2, v3 = t*S, y + 3*x*S, -R
c3 = 27*v1**2*v3**2 - 18*v1*v2*v3 + 16*v1 + v2**3*v3 - v2**2
E = c3*x**3 + (4 - 3*v2*v3)*x - 2*v3
G = x**3*S - t**2*R - x*(t + 1)
Q, Rem = divmod(E, G)
print("terms of E:", len(E), " of G:", len(G), " of K:", len(Q), " remainder zero:", Rem == 0)
ok = (Rem == 0 and Q*G == E)
if ok:
    names = ['S', 'R', 'x', 'y']
    terms = []
    for mon, c in zip(Q.monoms(), Q.coeffs()):
        parts = [str(int(c))] + [(f"{n}^{e}" if e > 1 else n) for n, e in zip(names, mon) if e > 0]
        terms.append("(" + ")*".join([parts[0]]) + ")" if False else "*".join(["(%s)" % parts[0]] + parts[1:]))
    open("gao_cofactor.txt", "w").write(" + ".join(terms))
    print("max degree of K per variable:", [max(m[i] for m in Q.monoms()) for i in range(4)], "total degree:", max(sum(m) for m in Q.monoms()))
print("RESULT: PASS" if ok else "RESULT: FAIL"); sys.exit(0 if ok else 1)
