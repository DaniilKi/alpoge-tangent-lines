import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Paper 03: the map is Gallagher's d = 2 member (seed `p(w) = 2w - 3w²`, `c = 1`, `b = -1/2`)

Source: A. Gallagher, Zenodo 10.5281/zenodo.21479195 (20 July 2026), Section 1, formula (2) and
Section 3, remark after Lemma 1 (the d = 2 seed underlies Alpöge's map).  With `c = 1`, `p(w) = 2w - 3w²`, `q(w) = w² - 2w³`
(from `c q' = w p'`), `κ = p'(1)/c = -4`, `a = -(1+κ)/(2+κ) = -3/2`, and `b = -1/2`:
`v = xy, t = x² z, u = 1+v, γ = 1 + a v + b t, w = u γ`,
`β = c + p(w)/γ = 1 + u (2 - 3w)`, `α = u + q(w)/γ² = u + u² (1 - 2w)` (the polynomial forms
`p(w)/γ = u (p/w)(w)`, `q(w)/γ² = u² (q/w²)(w)`, as in Gallagher's proof of polynomiality),
Gallagher's map `F_p = (α/x², β/x, x γ)`.

Paper statement (03, new remark): the map `(P,Q,R)` of 03 equals `(A, 2B, -2C)` where `(A,B,C) = F_p`,
in the same coordinates.  In cleared-denominator form: `x² P = α`, `x Q = 2 β`, `R = -2 x γ`.

Modelled: these three polynomial identities over a field of characteristic zero (`3/2`, `1/2` need
`2 ≠ 0`).  Not modelled: Gallagher's Theorem 1 and his choice of `a` and `b` (taken from his text); that these polynomial forms and the constants `c = 1`, `a = -3/2`, `b = -1/2` are what Gallagher's recipe gives for the seed `2w - 3w²` (checked by hand and in `c03_gallagher_seed.py`, not in Lean); `det_bookkeeping` is arithmetic only and does not compute `det JF_p`;
that `α, β` are divisible by `x², x` is the content of the exact check `c03_gallagher_seed.py`
(division in `Q[x,y,z]`) and here follows from the first two identities.
-/

namespace AlpogeGallagher

variable {K : Type*} [Field K] [CharZero K]

def tt (x y : K) : K := 1 + x * y
def SS (x y z : K) : K := tt x y ^ 2 * z + y ^ 2 * (3 * tt x y + 1)
def PP (x y z : K) : K := tt x y * SS x y z
def QQ (x y z : K) : K := y + 3 * x * SS x y z
def RR (x y z : K) : K := x ^ 3 * z + 3 * x ^ 2 * y - 2 * x

/-- `γ = 1 + a v + b t` with `a = -3/2`, `b = -1/2`, `v = xy`, `t = x² z`. -/
def gam (x y z : K) : K := 1 - 3 / 2 * (x * y) - 1 / 2 * (x ^ 2 * z)
def uu (x y : K) : K := 1 + x * y
def ww (x y z : K) : K := uu x y * gam x y z
def beta (x y z : K) : K := 1 + uu x y * (2 - 3 * ww x y z)
def alpha (x y z : K) : K := uu x y + uu x y ^ 2 * (1 - 2 * ww x y z)

/-- `x² P = α` (so `P = α/x²`, the first coordinate of Gallagher's map). -/
theorem P_eq (x y z : K) : x ^ 2 * PP x y z = alpha x y z := by
  simp only [PP, SS, tt, alpha, uu, ww, gam]; ring

/-- `x Q = 2 β` (so `Q = 2 β/x`, twice the second coordinate). -/
theorem Q_eq (x y z : K) : x * QQ x y z = 2 * beta x y z := by
  simp only [QQ, SS, tt, beta, uu, ww, gam]; ring

/-- `R = -2 (x γ)` (so `R` is `-2` times the third coordinate). -/
theorem R_eq (x y z : K) : RR x y z = -2 * (x * gam x y z) := by
  simp only [RR, gam]; ring

/-- Determinant bookkeeping: `det diag(1,2,-2) * (b c) = 1 * 2 * (-2) * (-1/2) = 2` for `c = 1`. -/
theorem det_bookkeeping : (1 : K) * 2 * (-2) * (-1 / 2) = 2 := by ring

end AlpogeGallagher

#print axioms AlpogeGallagher.P_eq
#print axioms AlpogeGallagher.Q_eq
#print axioms AlpogeGallagher.R_eq
#print axioms AlpogeGallagher.det_bookkeeping
