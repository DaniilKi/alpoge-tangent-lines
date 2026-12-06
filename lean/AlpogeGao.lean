import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Paper 03: Gao's identities (arXiv:2608.00222 v2, Theorem A.1 and its proof) as a certificate

Gao's notation: `F = (f₁,f₂,f₃)` (Alpöge's order),
`f₁ = (1+xy)³ z + y²(1+xy)(4+3xy)`, `f₂ = y + 3x(1+xy)² z + 3xy²(4+3xy)`, `f₃ = 2x - 3x²y - x³z`;
`c₃(v) = 27 v₁²v₃² - 18 v₁v₂v₃ + 16 v₁ + v₂³v₃ - v₂²`, `a₂(v) = ∂c₃/∂v₁ = 54 v₁v₃² - 18 v₂v₃ + 16`,
`h₁(x;v) = c₃(v) x³ + (4 - 3v₂v₃) x - 2v₃`.  Paper 03 uses (in the notes' coordinates
`(p,q,s) = (v₁,v₂,-v₃)`) that the discriminant of `H(v) = s v³ + 2v² - q v + 2p` is `-4 c₃(p,q,-s)` and that the
omitted curve is `{27 p s² = 4, 3 q s = -4}`.

Statements checked here (all over a commutative ring unless a division occurs):
* `graph_relation`:      `h₁(x; f₁(x,y,z), f₂(x,y,z), f₃(x,y,z)) = 0` (Gao, proof of Thm A.1, the graph relation).
  Certificate: with `t = 1+xy`, `S = t²z + y²(3t+1)`, `R = x³z + 3x²y - 2x` one has `f₁ = tS`, `f₂ = y + 3xS`,
  `f₃ = -R`, and `h₁ = K·G` with `G = x³S - t²R - x(t+1)` (the tangent identity of 03, `G = 0`) and
  `K = -27 x³ S² R - 9 x² S + xy - 2` (found with `checks/c03_gao_cofactor.py`).
* `a2_sq`:  `a₂² - 4(4 - 3v₂v₃)³ = 108 v₃² c₃`;  `disc_h1`: the discriminant of the cubic `h₁` in `x`, written with the
  standard cubic discriminant `B²C² - 4AC³ - 4B³D - 27A²D² + 18ABCD`, equals `-c₃ a₂²`;
  `E_identity`: `E(v₂v₃, v₁v₃²) = v₃² c₃` with `E(X,Y) = X³ - X² - 18XY + 16Y + 27Y²`.
* `disc_H`: that standard discriminant of `H` is `-4 c₃(p,q,-s)`; `omitted_curve`: on `(p,q,s) = (a²/3, 2a, -2/(3a))`,
  `a ≠ 0`, `27 p s² = 4`, `3 q s = -4` and `c₃(p,q,-s) = 0`.

Not modelled: that the cubic-discriminant formula is the discriminant of a polynomial (we use the explicit formula,
which agrees with the standard cubic discriminant formula; it was checked against SymPy's discriminant, not in Lean); the geometric consequences (they are in `AlpogeCount.lean`).
-/

namespace AlpogeGao

section Ring
variable {K : Type*} [CommRing K]

def c3 (a b c : K) : K := 27 * a ^ 2 * c ^ 2 - 18 * a * b * c + 16 * a + b ^ 3 * c - b ^ 2
def a2 (a b c : K) : K := 54 * a * c ^ 2 - 18 * b * c + 16
def h1 (x a b c : K) : K := c3 a b c * x ^ 3 + (4 - 3 * b * c) * x - 2 * c
def cubicDisc (A B C D : K) : K := B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D
def EE (X Y : K) : K := X ^ 3 - X ^ 2 - 18 * X * Y + 16 * Y + 27 * Y ^ 2

/-- Abstract form of the graph relation: modulo the tangent identity `G = 0`. -/
theorem graph_relation_abstract (x y S R : K)
    (hG : x ^ 3 * S - (1 + x * y) ^ 2 * R - x * ((1 + x * y) + 1) = 0) :
    h1 x ((1 + x * y) * S) (y + 3 * x * S) (-R) = 0 := by
  unfold h1 c3
  linear_combination (-27 * x ^ 3 * S ^ 2 * R - 9 * x ^ 2 * S + x * y - 2) * hG

def tt (x y : K) : K := 1 + x * y
def SS (x y z : K) : K := tt x y ^ 2 * z + y ^ 2 * (3 * tt x y + 1)
def RR (x y z : K) : K := x ^ 3 * z + 3 * x ^ 2 * y - 2 * x
def f1 (x y z : K) : K := (1 + x * y) ^ 3 * z + y ^ 2 * (1 + x * y) * (4 + 3 * (x * y))
def f2 (x y z : K) : K := y + 3 * x * (1 + x * y) ^ 2 * z + 3 * x * y ^ 2 * (4 + 3 * (x * y))
def f3 (x y z : K) : K := 2 * x - 3 * x ^ 2 * y - x ^ 3 * z

/-- Gao, proof of Theorem A.1: `h₁(x; F(x,y,z)) = 0`. -/
theorem graph_relation (x y z : K) : h1 x (f1 x y z) (f2 x y z) (f3 x y z) = 0 := by
  have hG : x ^ 3 * SS x y z - (1 + x * y) ^ 2 * RR x y z - x * ((1 + x * y) + 1) = 0 := by
    unfold SS RR tt; ring
  have e1 : f1 x y z = (1 + x * y) * SS x y z := by unfold f1 SS tt; ring
  have e2 : f2 x y z = y + 3 * x * SS x y z := by unfold f2 SS tt; ring
  have e3 : f3 x y z = -RR x y z := by unfold f3 RR; ring
  rw [e1, e2, e3]
  exact graph_relation_abstract x y _ _ hG

theorem a2_sq (a b c : K) : a2 a b c ^ 2 - 4 * (4 - 3 * b * c) ^ 3 = 108 * c ^ 2 * c3 a b c := by
  unfold a2 c3; ring

/-- the discriminant of `h₁` as a cubic in `x` (`A = c₃, B = 0, C = 4 - 3 v₂v₃, D = -2 v₃`) is `-c₃ a₂²`. -/
theorem disc_h1 (a b c : K) :
    cubicDisc (c3 a b c) 0 (4 - 3 * b * c) (-2 * c) = -(c3 a b c) * a2 a b c ^ 2 := by
  unfold cubicDisc a2 c3; ring

theorem E_identity (a b c : K) : EE (b * c) (a * c ^ 2) = c ^ 2 * c3 a b c := by
  unfold EE c3; ring

/-- notes' coordinates: the discriminant of `H(v) = s v³ + 2v² - q v + 2p` is `-4 c₃(p,q,-s)`. -/
theorem disc_H (p q s : K) : cubicDisc s 2 (-q) (2 * p) = -4 * c3 p q (-s) := by
  unfold cubicDisc c3; ring

end Ring

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- the omitted curve `(p,q,s) = (a²/3, 2a, -2/(3a))`, `a ≠ 0`. -/
theorem omitted_curve (a : K) (ha : a ≠ 0) :
    27 * (a ^ 2 / 3) * (-2 / (3 * a)) ^ 2 = 4 ∧ 3 * (2 * a) * (-2 / (3 * a)) = -4 ∧
      c3 (a ^ 2 / 3) (2 * a) (-(-2 / (3 * a))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp <;> ring
  · field_simp <;> ring
  · unfold c3; field_simp <;> ring

end Field

end AlpogeGao

#print axioms AlpogeGao.graph_relation_abstract
#print axioms AlpogeGao.graph_relation
#print axioms AlpogeGao.a2_sq
#print axioms AlpogeGao.disc_h1
#print axioms AlpogeGao.E_identity
#print axioms AlpogeGao.disc_H
#print axioms AlpogeGao.omitted_curve
