"""Exact checks for the sign convention in the one-page proof."""
import sympy as sp


x, y, z = sp.symbols("x y z")
t = 1 + x * y
S = t**2 * z + y**2 * (3 * t + 1)
F = sp.Matrix([t * S, y + 3 * x * S, x**3 * z + 3 * x**2 * y - 2 * x])
assert sp.expand(F.jacobian([x, y, z]).det()) == 2
for point in [(0, 1, -4), (-2, 1, 2), (2, -sp.Rational(1, 2), sp.Rational(5, 4))]:
    assert F.subs(dict(zip((x, y, z), point))) == sp.Matrix([0, 1, 0])

u, v, r, p, q = sp.symbols("u v r p q")
P = v**2 + r * v**3 + u * v
Q = 4 * v + 3 * r * v**2 + 2 * u
cubic = r * v**3 + 2 * v**2 - q * v + 2 * p
assert sp.expand(cubic.subs({p: P, q: Q})) == 0
assert sp.expand(cubic.diff(v).subs(q, Q) + 2 * u) == 0
print("Jacobian = 2. All three inputs map to (0, 1, 0). Both cubic identities hold.")
