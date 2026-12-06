import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Paper 03: the explicit facts about Alpöge's map (Jacobian, collision)

Paper statement: "Put t = 1+xy, S = t²z + y²(3t+1), (P,Q,R) = (tS, y+3xS, x³z+3x²y-2x).
The Jacobian determinant is 2 (sign convention of the note), and
F(0,1,-4) = F(-2,1,2) = F(2,-1/2,5/4) = (0,1,0)."

Modelled: the polynomials in `ℤ[x,y,z]` (type `MvPolynomial (Fin 3) ℤ`), the Jacobian matrix built
from the formal partial derivatives `MvPolynomial.pderiv`, its determinant by `Matrix.det`; the
three collision points evaluated in `ℚ` with `MvPolynomial.eval`.
Not modelled: the sign convention relative to the original announcement (the note's (P,Q,R) is
(F₁,F₂,-F₃) of the original; this is the python check `c03_equiv05_cert.py`, not Lean).
-/

namespace AlpogeJacobian

open MvPolynomial

abbrev Pol := MvPolynomial (Fin 3) ℤ

noncomputable def x : Pol := X 0
noncomputable def y : Pol := X 1
noncomputable def z : Pol := X 2
noncomputable def t : Pol := 1 + x * y
noncomputable def S : Pol := t ^ 2 * z + y ^ 2 * (3 * t + 1)
noncomputable def P : Pol := t * S
noncomputable def Q : Pol := y + 3 * x * S
noncomputable def R : Pol := x ^ 3 * z + 3 * x ^ 2 * y - 2 * x

/-- The three components. -/
noncomputable def Fv : Fin 3 → Pol := ![P, Q, R]

/-- The Jacobian matrix: entry `(i,j)` is `∂ Fv i / ∂ X_j`. -/
noncomputable def jac : Matrix (Fin 3) (Fin 3) Pol := Matrix.of fun i j => pderiv j (Fv i)

set_option maxRecDepth 8000

lemma pd3 (i : Fin 3) : pderiv i (3 : Pol) = 0 := by
  simpa using Derivation.map_natCast (pderiv i) 3

lemma pd2 (i : Fin 3) : pderiv i (2 : Pol) = 0 := by
  simpa using Derivation.map_natCast (pderiv i) 2

lemma dP0 : pderiv 0 P = 3*x^2*y^3*z + 6*x*y^4 + 6*x*y^2*z + 7*y^3 + 3*y*z := by
  simp [P, S, t, x, y, z, pderiv_X, pd3]; ring
lemma dP1 : pderiv 1 P = 3*x^3*y^2*z + 12*x^2*y^3 + 6*x^2*y*z + 21*x*y^2 + 3*x*z + 8*y := by
  simp [P, S, t, x, y, z, pderiv_X, pd3]; ring
lemma dP2 : pderiv 2 P = x^3*y^3 + 3*x^2*y^2 + 3*x*y + 1 := by
  simp [P, S, t, x, y, z, pderiv_X, pd3]; ring
lemma dQ0 : pderiv 0 Q = 9*x^2*y^2*z + 18*x*y^3 + 12*x*y*z + 12*y^2 + 3*z := by
  simp [Q, S, t, x, y, z, pderiv_X, pd3]; ring
lemma dQ1 : pderiv 1 Q = 6*x^3*y*z + 27*x^2*y^2 + 6*x^2*z + 24*x*y + 1 := by
  simp [Q, S, t, x, y, z, pderiv_X, pd3]; ring
lemma dQ2 : pderiv 2 Q = 3*x^3*y^2 + 6*x^2*y + 3*x := by
  simp [Q, S, t, x, y, z, pderiv_X, pd3]; ring
lemma dR0 : pderiv 0 R = 3*x^2*z + 6*x*y - 2 := by
  simp [R, x, y, z, pderiv_X, pd2, pd3]; ring
lemma dR1 : pderiv 1 R = 3*x^2 := by
  simp [R, x, y, z, pderiv_X, pd2, pd3]<;> ring
lemma dR2 : pderiv 2 R = x^3 := by
  simp [R, x, y, z, pderiv_X, pd2, pd3]<;> ring

/-- The Jacobian determinant of the note's map is the constant `2` (the printed sign convention). -/
theorem det_jac : jac.det = 2 := by
  rw [Matrix.det_fin_three]
  have e00 : jac 0 0 = pderiv 0 P := rfl
  have e01 : jac 0 1 = pderiv 1 P := rfl
  have e02 : jac 0 2 = pderiv 2 P := rfl
  have e10 : jac 1 0 = pderiv 0 Q := rfl
  have e11 : jac 1 1 = pderiv 1 Q := rfl
  have e12 : jac 1 2 = pderiv 2 Q := rfl
  have e20 : jac 2 0 = pderiv 0 R := rfl
  have e21 : jac 2 1 = pderiv 1 R := rfl
  have e22 : jac 2 2 = pderiv 2 R := rfl
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  rw [dP0, dP1, dP2, dQ0, dQ1, dQ2, dR0, dR1, dR2]
  ring

/-- Evaluation of a polynomial at a rational point. -/
noncomputable def ev (f : Pol) (a b c : ℚ) : ℚ := aeval ![a, b, c] f

/-- The map as a function on triples of rationals. -/
noncomputable def F (a b c : ℚ) : ℚ × ℚ × ℚ := (ev P a b c, ev Q a b c, ev R a b c)

theorem collision1 : F 0 1 (-4) = (0, 1, 0) := by
  simp [F, ev, P, Q, R, S, t, x, y, z]
  norm_num

theorem collision2 : F (-2) 1 2 = (0, 1, 0) := by
  simp [F, ev, P, Q, R, S, t, x, y, z]
  norm_num

theorem collision3 : F 2 (-1/2) (5/4) = (0, 1, 0) := by
  simp [F, ev, P, Q, R, S, t, x, y, z]
  norm_num

/-- The map is not injective: distinct points have the same image.  Hence it has no left inverse
(in particular no polynomial inverse), although its Jacobian determinant is the nonzero constant 2. -/
theorem not_injective : ¬ Function.Injective (fun w : ℚ × ℚ × ℚ => F w.1 w.2.1 w.2.2) := by
  intro h
  have h12 := @h (0, 1, -4) (-2, 1, 2) (by simp only [collision1, collision2])
  simp at h12

end AlpogeJacobian

#print axioms AlpogeJacobian.det_jac
#print axioms AlpogeJacobian.collision1
#print axioms AlpogeJacobian.collision2
#print axioms AlpogeJacobian.collision3
#print axioms AlpogeJacobian.not_injective
