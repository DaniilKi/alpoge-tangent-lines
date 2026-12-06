import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Paper 03: two polynomial identities, and the relation to the integer family of paper 05 (d = 3)

Paper statements.
* (03, "The map and its tangents") `x³ S - t² R = x (t+1)`, with `t = 1 + xy`,
  `S = t² z + y² (3t+1)`, `R = x³ z + 3x² y - 2x`.
* (03, new remark) with `(X,Y,Z) = (x/2, y, -2z)` the cleared-denominator numerators of the
  d = 3 member of the integer family of paper 05 (parameters `b = 2, c = 1, k = 1, m = 2`,
  `γ = 1`: `t₀ = 1 + 2XY`, `A = 1 + X(XZ - 3Y)`, `R₀ = X A`, numerators
  `N_P = 2 A t₀³ - t₀ - t₀²` of `P₀ = N_P/(2X²)` and `N_Q = 3 A t₀² - 2 t₀ - 1` of `Q₀ = N_Q/X`)
  are `-x² P`, `-(x/2) Q`, and `R₀ = -R/4`.  So `(P₀,Q₀,R₀) = D ∘ ... ` is the 03 map up to the
  diagonal rescalings `diag(1/2,1,-2)` of the source and `diag(-1/2,-1,-4)` of the target.

Modelled: the polynomial identities over any field of characteristic zero (the factor `1/2`
needs `2 ≠ 0`).  Not modelled: the formulas of paper 05 for general `d` (they are in the Lean
files of that paper); the numerators above are the paper 05 formulas specialised by hand, and
the match with the text of paper 05 is the Python check `c03_equiv05_cert.py`.
-/

namespace AlpogeEquiv05

section CommRing
variable {K : Type*} [CommRing K]

def tt (x y : K) : K := 1 + x * y
def SS (x y z : K) : K := tt x y ^ 2 * z + y ^ 2 * (3 * tt x y + 1)
def PP (x y z : K) : K := tt x y * SS x y z
def QQ (x y z : K) : K := y + 3 * x * SS x y z
def RR (x y z : K) : K := x ^ 3 * z + 3 * x ^ 2 * y - 2 * x

/-- 03: `x³ S - t² R = x (t+1)`. -/
theorem tangent_identity (x y z : K) :
    x ^ 3 * SS x y z - tt x y ^ 2 * RR x y z = x * (tt x y + 1) := by
  unfold SS tt RR; ring

/-- Solving `R = x³z + 3x²y - 2x` for `x³ z` (used to pass between `(x,y,z)` and `(u,v,R)`). -/
theorem R_eq (x y z : K) : x ^ 3 * z = RR x y z - 3 * x ^ 2 * y + 2 * x := by
  unfold RR; ring

end CommRing

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- The d = 3 data of paper 05 at `(X,Y,Z)`. -/
def t0 (X Y : K) : K := 1 + 2 * X * Y
def A0 (X Y Z : K) : K := 1 + X * (X * Z - 3 * Y)
def NP (X Y Z : K) : K := 2 * A0 X Y Z * t0 X Y ^ 3 - t0 X Y - t0 X Y ^ 2
def NQ (X Y Z : K) : K := 3 * A0 X Y Z * t0 X Y ^ 2 - 2 * t0 X Y - 1
def R0 (X Y Z : K) : K := X * A0 X Y Z

/-- `N_P(x/2, y, -2z) = -x² P(x,y,z)`. -/
theorem numerator_P (x y z : K) :
    NP (x / 2) y (-2 * z) = -x ^ 2 * PP x y z := by
  unfold NP A0 t0 PP SS tt; ring

/-- `N_Q(x/2, y, -2z) = -(x/2) Q(x,y,z)`. -/
theorem numerator_Q (x y z : K) :
    NQ (x / 2) y (-2 * z) = -(x / 2) * QQ x y z := by
  unfold NQ A0 t0 QQ SS tt; ring

/-- `R_0(x/2, y, -2z) = -R(x,y,z)/4`. -/
theorem third_coordinate (x y z : K) :
    R0 (x / 2) y (-2 * z) = -(RR x y z) / 4 := by
  unfold R0 A0 RR; ring

/-- Determinant bookkeeping: `det diag(-1/2,-1,-4) * det diag(1/2,1,-2) * 1 = 2`. -/
theorem det_bookkeeping : ((-1 / 2 : K) * (-1) * (-4)) * ((1 / 2 : K) * 1 * (-2)) * 1 = 2 := by
  ring

end Field

end AlpogeEquiv05

#print axioms AlpogeEquiv05.tangent_identity
#print axioms AlpogeEquiv05.numerator_P
#print axioms AlpogeEquiv05.numerator_Q
#print axioms AlpogeEquiv05.third_coordinate
#print axioms AlpogeEquiv05.det_bookkeeping
