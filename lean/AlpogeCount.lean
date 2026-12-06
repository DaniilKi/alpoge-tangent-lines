import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Paper 03: every fibre of Alpöge's map

Paper statements (03, "Reconstructing every fibre"): at a target (p,q,s), put
`H(v) = s v³ + 2 v² - q v + 2 p`.  Each simple root `v` of `H` gives exactly one preimage with
`x ≠ 0`, namely `u = -H'(v)/2`, `x = 1/u`, `y = v - u`, `z = (s - 3x²y + 2x)/x³`; every preimage
with `x ≠ 0` arises this way; the plane `x = 0` contributes exactly `(0, q, p - 4q²)` when
`s = 0` and nothing otherwise; the omitted targets are exactly those with `H = s (v-a)³`,
i.e. `(p,q,s) = (a²/3, 2a, -2/(3a))`.

Modelled: the map `F = (P,Q,R)` of the note as a function on `K × K × K` for a field `K` of
characteristic zero (the surjectivity statement needs `IsAlgClosed K`, e.g. `K = ℂ`).
Not modelled: the Jacobian (see `AlpogeJacobian.lean`), the tangent-line geometry (it is only the
motivation for the formulas, not used in the proofs).
-/

namespace AlpogeFibres

variable {K : Type*} [Field K] [CharZero K]

def Pf (x y z : K) : K := (1 + x*y) * ((1 + x*y)^2 * z + y^2 * (3*(1 + x*y) + 1))
def Qf (x y z : K) : K := y + 3*x*((1 + x*y)^2 * z + y^2 * (3*(1 + x*y) + 1))
def Rf (x y z : K) : K := x^3 * z + 3*x^2*y - 2*x
def F (w : K × K × K) : K × K × K := (Pf w.1 w.2.1 w.2.2, Qf w.1 w.2.1 w.2.2, Rf w.1 w.2.1 w.2.2)

/-- `H_{p,q,s}` and its derivative. -/
def H (p q s v : K) : K := s*v^3 + 2*v^2 - q*v + 2*p
def H' (q s v : K) : K := 3*s*v^2 + 4*v - q

/-- Simple roots of `H`. -/
def simpleRoots (p q s : K) : Set K := {v | H p q s v = 0 ∧ H' q s v ≠ 0}

/-- The fibre. -/
def fibre (p q s : K) : Set (K × K × K) := {w | F w = (p, q, s)}

/-- `u = -H'(v)/2`. -/
def uu (q s v : K) : K := -(H' q s v) / 2

/-- The preimage attached to a root `v`. -/
def pt (q s v : K) : K × K × K :=
  (1 / uu q s v, v - uu q s v,
    (s - 3*(1 / uu q s v)^2*(v - uu q s v) + 2*(1 / uu q s v)) / (1 / uu q s v)^3)

lemma chartP (x y z : K) (hx : x ≠ 0) :
    Pf x y z = ((1 + x*y)/x)^2 + Rf x y z * ((1 + x*y)/x)^3 + ((1 + x*y)/x) * (1/x) := by
  unfold Pf Rf; field_simp; ring

lemma chartQ (x y z : K) (hx : x ≠ 0) :
    Qf x y z = 4*((1 + x*y)/x) + 3*Rf x y z*((1 + x*y)/x)^2 + 2*(1/x) := by
  unfold Qf Rf; field_simp; ring

/-- Forward direction of the chart `x ≠ 0`: a preimage gives a simple root `v = (1+xy)/x`,
and `H'(v) = -2/x`. -/
lemma root_of_preimage (p q s x y z : K) (hx : x ≠ 0) (h : F (x, y, z) = (p, q, s)) :
    H p q s ((1 + x*y)/x) = 0 ∧ H' q s ((1 + x*y)/x) = -2 * (1/x) := by
  simp only [F, Prod.mk.injEq] at h
  obtain ⟨hp, hq, hs⟩ := h
  have hP := chartP x y z hx
  have hQ := chartQ x y z hx
  subst hp hq hs
  constructor
  · unfold H; rw [hP, hQ]; ring
  · unfold H'; rw [hQ]; ring

lemma one_div_uu (q s v : K) (h : uu q s v ≠ 0) : 1 / (1 / uu q s v) = uu q s v := by
  rw [one_div_one_div]

/-- Backward direction: the preimage built from a simple root. -/
lemma preimage_of_root (p q s v : K) (hv : v ∈ simpleRoots p q s) :
    F (pt q s v) = (p, q, s) := by
  obtain ⟨hH, hH'⟩ := hv
  have hu : uu q s v ≠ 0 := by
    unfold uu
    intro h0
    apply hH'
    linear_combination (-2 : K) * h0
  set u := uu q s v with hu_def
  have hxne : (1 / u) ≠ 0 := one_div_ne_zero hu
  have hv' : (1 + (1 / u) * (v - u)) / (1 / u) = v := by
    field_simp; ring
  have hR : Rf (1 / u) (v - u) ((s - 3*(1 / u)^2*(v - u) + 2*(1 / u)) / (1 / u)^3) = s := by
    unfold Rf; field_simp; ring
  have hP := chartP (1 / u) (v - u) ((s - 3*(1 / u)^2*(v - u) + 2*(1 / u)) / (1 / u)^3) hxne
  have hQ := chartQ (1 / u) (v - u) ((s - 3*(1 / u)^2*(v - u) + 2*(1 / u)) / (1 / u)^3) hxne
  rw [hv', hR, one_div_one_div] at hP hQ
  have hu2 : 2 * u = q - 3*s*v^2 - 4*v := by
    rw [hu_def]; unfold uu H'; ring
  unfold F pt
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hP]
    unfold H at hH
    linear_combination (-1/2 : K) * hH + (v/2 : K) * hu2
  · rw [hQ]; linear_combination hu2
  · exact hR


lemma uu_ne (p q s v : K) (hv : v ∈ simpleRoots p q s) : uu q s v ≠ 0 := by
  obtain ⟨_, hH'⟩ := hv
  unfold uu
  intro h0
  apply hH'
  linear_combination (-2 : K) * h0

lemma v_of_pt (q s v : K) (hu : uu q s v ≠ 0) :
    (1 + (pt q s v).1 * (pt q s v).2.1) / (pt q s v).1 = v := by
  unfold pt
  field_simp
  ring

/-- Chart `x ≠ 0`: the preimages with `x ≠ 0` are exactly the points attached to simple roots. -/
theorem fibre_pos (p q s : K) :
    {w | w ∈ fibre p q s ∧ w.1 ≠ 0} = pt q s '' simpleRoots p q s := by
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨hw, hx⟩
    have hw' : F (x, y, z) = (p, q, s) := hw
    obtain ⟨h1, h2⟩ := root_of_preimage p q s x y z hx hw'
    refine ⟨(1 + x*y)/x, ⟨h1, ?_⟩, ?_⟩
    · rw [h2]; simp [hx]
    · have hu : uu q s ((1 + x*y)/x) = 1 / x := by
        unfold uu; rw [h2]; ring
      have hR : Rf x y z = s := by
        simp only [F, Prod.mk.injEq] at hw'; exact hw'.2.2
      unfold pt
      rw [hu]
      simp only [Prod.mk.injEq, one_div_one_div]
      refine ⟨by trivial, ?_, ?_⟩
      · field_simp; ring
      · unfold Rf at hR
        rw [← hR]; field_simp; ring
  · rintro ⟨v, hv, h⟩
    rw [← h]
    refine ⟨preimage_of_root p q s v hv, ?_⟩
    have hu := uu_ne p q s v hv
    show 1 / uu q s v ≠ 0
    exact one_div_ne_zero hu

theorem pt_injOn (p q s : K) : Set.InjOn (pt q s) (simpleRoots p q s) := by
  intro v hv v' hv' h
  have a := v_of_pt q s v (uu_ne p q s v hv)
  have b := v_of_pt q s v' (uu_ne p q s v' hv')
  rw [← a, ← b, h]

lemma F_zero (y z : K) : F ((0 : K), y, z) = (z + 4*y^2, y, 0) := by
  simp only [F, Pf, Qf, Rf, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The plane `x = 0`: no preimages unless `s = 0`. -/
theorem fibre_zero_of_ne (p q s : K) (hs : s ≠ 0) :
    {w | w ∈ fibre p q s ∧ w.1 = 0} = ∅ := by
  ext ⟨x, y, z⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hw, hx⟩
  have hx : x = 0 := hx
  subst hx
  have hw' : F ((0 : K), y, z) = (p, q, s) := hw
  rw [F_zero] at hw'
  simp only [Prod.mk.injEq] at hw'
  exact hs hw'.2.2.symm

/-- The plane `x = 0` contributes exactly the point `(0, q, p - 4q²)` when `s = 0`. -/
theorem fibre_zero_of_eq (p q : K) :
    {w | w ∈ fibre p q 0 ∧ w.1 = 0} = {((0 : K), q, p - 4*q^2)} := by
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨hw, hx⟩
    have hx : x = 0 := hx
    subst hx
    have hw' : F ((0 : K), y, z) = (p, q, 0) := hw
    rw [F_zero] at hw'
    simp only [Prod.mk.injEq] at hw'
    obtain ⟨h1, h2, _⟩ := hw'
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨trivial, h2, ?_⟩
    rw [← h2]; linear_combination h1
  · intro h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    show F ((0 : K), y, p - 4*y^2) = (p, y, 0)
    rw [F_zero]; simp

lemma exists_of_simple (p q s v : K) (hv : v ∈ simpleRoots p q s) : ∃ w, F w = (p, q, s) :=
  ⟨pt q s v, preimage_of_root p q s v hv⟩

lemma exists_of_s_zero (p q : K) : ∃ w, F w = (p, q, (0 : K)) :=
  ⟨((0 : K), q, p - 4*q^2), by rw [F_zero]; simp⟩

open Polynomial in
/-- The omitted targets.  Over an algebraically closed field of characteristic zero, `(p,q,s)` is
not in the image of `F` iff `27 p s² = 4` and `3 q s = -4`, i.e. `(p,q,s) = (a²/3, 2a, -2/(3a))`
with `a = -2/(3s)`. -/
theorem not_mem_image_iff [IsAlgClosed K] (p q s : K) :
    (¬ ∃ w, F w = (p, q, s)) ↔ (27*p*s^2 = 4 ∧ 3*q*s = -4) := by
  constructor
  · intro hno
    have hs : s ≠ 0 := by
      rintro rfl; exact hno (exists_of_s_zero p q)
    have hdeg : (C s * X^3 + C (2 : K) * X^2 + C (-q) * X + C (2*p)).degree = 3 :=
      Polynomial.degree_cubic hs
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (C s * X^3 + C (2 : K) * X^2 + C (-q) * X + C (2*p))
      (by rw [hdeg]; norm_num)
    have hr' : s*r^3 + 2*r^2 - q*r + 2*p = 0 := by
      have := hr
      simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at this
      linear_combination this
    by_cases hd : H' q s r = 0
    · have hq : q = 3*s*r^2 + 4*r := by unfold H' at hd; linear_combination (-1 : K) * hd
      have hp : p = s*r^3 + r^2 := by
        linear_combination (1/2 : K) * hr' + (r/2 : K) * hq
      by_cases h3 : 3*s*r = -2
      · refine ⟨?_, ?_⟩
        · rw [hp]; linear_combination ((3*s*r+2)*(3*s*r-1)) * h3
        · rw [hq]; linear_combination (3*s*r+2) * h3
      · exfalso
        apply hno
        have hne : (2 + 3*s*r) ≠ 0 := fun h => h3 (by linear_combination h)
        refine exists_of_simple p q s (-(2 + 2*s*r)/s) ⟨?_, ?_⟩
        · unfold H; rw [hp, hq]; field_simp; ring
        · have : H' q s (-(2 + 2*s*r)/s) = (2 + 3*s*r)^2 / s := by
            unfold H'; rw [hq]; field_simp; ring
          rw [this]
          exact div_ne_zero (pow_ne_zero 2 hne) hs
    · exfalso
      exact hno (exists_of_simple p q s r ⟨by unfold H; linear_combination hr', hd⟩)
  · rintro ⟨h27, h3⟩ ⟨⟨x, y, z⟩, hw⟩
    have hs : s ≠ 0 := by
      rintro rfl
      have h4 : (4 : K) = 0 := by linear_combination h3
      norm_num at h4
    have hx : x ≠ 0 := by
      intro hx0
      subst hx0
      rw [F_zero] at hw
      simp only [Prod.mk.injEq] at hw
      exact hs hw.2.2.symm
    obtain ⟨hH, hH'⟩ := root_of_preimage p q s x y z hx hw
    have hq : q = -4/(3*s) := by field_simp; linear_combination h3
    have hp : p = 4/(27*s^2) := by field_simp; linear_combination h27
    have hHform : H p q s ((1 + x*y)/x) = s*((1 + x*y)/x + 2/(3*s))^3 := by
      unfold H; rw [hp, hq]; field_simp; ring
    rw [hHform] at hH
    have hv : (1 + x*y)/x + 2/(3*s) = 0 := by
      rcases mul_eq_zero.mp hH with h | h
      · exact absurd h hs
      · exact pow_eq_zero_iff (by norm_num) |>.mp h
    have hv' : (1 + x*y)/x = -2/(3*s) := by linear_combination hv
    have h0 : H' q s ((1 + x*y)/x) = 0 := by
      unfold H'; rw [hq, hv']; field_simp; ring
    rw [hH'] at h0
    simp [hx] at h0

end AlpogeFibres


/-!
# Paper 03: the number of simple roots of a cubic or a quadratic over an algebraically closed field

Paper statement (03, "Reconstructing every fibre"): "For `s = 0`, the quadratic has zero or two simple
roots.  For `s ≠ 0`, the cubic has zero, one or three simple roots."

Modelled: a polynomial `f ≠ 0` over an algebraically closed field `K`; a *simple root* is `v` with
`f(v) = 0` and `f'(v) ≠ 0` (this is root multiplicity one, proved below).  Pure counting:
the multiplicities of the distinct roots add up to `deg f`.
-/

open Polynomial

namespace RootCount

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Simple roots (as in `AlpogeFibres.simpleRoots`): `f v = 0` and `f' v ≠ 0`. -/
def simple (f : K[X]) : Set K := {v | f.eval v = 0 ∧ (derivative f).eval v ≠ 0}

theorem mem_simple_iff (f : K[X]) (hf : f ≠ 0) (v : K) :
    v ∈ simple f ↔ f.rootMultiplicity v = 1 := by
  have h1 := one_lt_rootMultiplicity_iff_isRoot (p := f) (t := v) hf
  have h2 := rootMultiplicity_pos hf (x := v)
  simp only [simple, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hr, hd⟩
    have hpos : 0 < f.rootMultiplicity v := h2.mpr hr
    have hnot : ¬ 1 < f.rootMultiplicity v := fun h => hd (h1.mp h).2
    omega
  · intro h
    have hpos : 0 < f.rootMultiplicity v := by omega
    have hr : f.IsRoot v := h2.mp hpos
    refine ⟨hr, fun hd => ?_⟩
    have : 1 < f.rootMultiplicity v := h1.mpr ⟨hr, hd⟩
    omega

open Classical in
/-- The simple roots, as a finset of the distinct roots with count `1`. -/
theorem simple_eq_filter (f : K[X]) (hf : f ≠ 0) :
    simple f = ↑(f.roots.toFinset.filter (fun v => f.roots.count v = 1)) := by
  ext v
  simp only [Finset.coe_filter, Multiset.mem_toFinset, Set.mem_setOf_eq, mem_roots hf,
    count_roots, IsRoot.def]
  rw [mem_simple_iff f hf]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hz
    rw [rootMultiplicity_eq_zero hz] at h
    exact absurd h (by norm_num)
  · exact fun h => h.2

open Classical in
/-- Counting: `|S| + Σ_{O} count = deg f`, `Σ_O count ≥ 2 |O|`. -/
theorem count_identity (f : K[X]) (hf : f ≠ 0) :
    ∃ S O : Finset K, (simple f = ↑S) ∧ S.card + (∑ v ∈ O, f.roots.count v) = f.natDegree ∧
      2 * O.card ≤ ∑ v ∈ O, f.roots.count v := by
  refine ⟨f.roots.toFinset.filter (fun v => f.roots.count v = 1),
    f.roots.toFinset.filter (fun v => ¬ f.roots.count v = 1), simple_eq_filter f hf, ?_, ?_⟩
  · have h := Multiset.toFinset_sum_count_eq f.roots
    rw [← Finset.sum_filter_add_sum_filter_not f.roots.toFinset (fun v => f.roots.count v = 1)]
      at h
    have hS : ∑ v ∈ f.roots.toFinset.filter (fun v => f.roots.count v = 1), f.roots.count v
        = (f.roots.toFinset.filter (fun v => f.roots.count v = 1)).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
    rw [hS, IsAlgClosed.card_roots_eq_natDegree] at h
    exact h
  · have : ∀ v ∈ f.roots.toFinset.filter (fun v => ¬ f.roots.count v = 1), 2 ≤ f.roots.count v := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
      have : 0 < f.roots.count v := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv1)
      omega
    calc 2 * (f.roots.toFinset.filter (fun v => ¬ f.roots.count v = 1)).card
        = ∑ v ∈ f.roots.toFinset.filter (fun v => ¬ f.roots.count v = 1), 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum this

/-- The set of simple roots of a nonzero polynomial is finite. -/
theorem simple_finite (f : K[X]) (hf : f ≠ 0) : (simple f).Finite := by
  classical
  rw [simple_eq_filter f hf]; exact Finset.finite_toSet _

/-- A cubic has `0`, `1` or `3` simple roots. -/
theorem simple_card_cubic (f : K[X]) (hf : f ≠ 0) (h3 : f.natDegree = 3) :
    (simple f).ncard = 0 ∨ (simple f).ncard = 1 ∨ (simple f).ncard = 3 := by
  obtain ⟨S, O, hS, hsum, hO⟩ := count_identity f hf
  rw [hS, Set.ncard_coe_finset]
  rw [h3] at hsum
  have hO1 : O.card ≤ 1 := by omega
  rcases Nat.lt_or_ge O.card 1 with h | h
  · have : O.card = 0 := by omega
    rw [Finset.card_eq_zero] at this
    subst this
    simp at hsum
    omega
  · have : O.card = 1 := by omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp this
    simp at hsum hO
    omega

/-- A quadratic has `0` or `2` simple roots. -/
theorem simple_card_quad (f : K[X]) (hf : f ≠ 0) (h2 : f.natDegree = 2) :
    (simple f).ncard = 0 ∨ (simple f).ncard = 2 := by
  classical
  obtain ⟨S, O, hS, hsum, hO⟩ := count_identity f hf
  rw [hS, Set.ncard_coe_finset]
  rw [h2] at hsum
  rcases Nat.lt_or_ge O.card 1 with h | h
  · have : O.card = 0 := by omega
    rw [Finset.card_eq_zero] at this
    subst this
    simp at hsum
    omega
  · have hle : (∑ v ∈ O, f.roots.count v) ≤ 2 := by omega
    omega

end RootCount


namespace AlpogeFibres

variable {K : Type*} [Field K] [CharZero K]

open Polynomial in
/-- `H` as a polynomial. -/
noncomputable def Hpoly (p q s : K) : K[X] := C s * X^3 + C (2 : K) * X^2 + C (-q) * X + C (2*p)

open Polynomial in
lemma eval_Hpoly (p q s v : K) : (Hpoly p q s).eval v = H p q s v := by
  simp [Hpoly, H]; ring

open Polynomial in
lemma eval_deriv_Hpoly (p q s v : K) : (derivative (Hpoly p q s)).eval v = H' q s v := by
  simp [Hpoly, H', derivative_X_pow]; ring

open Polynomial in
lemma simpleRoots_eq (p q s : K) : simpleRoots p q s = RootCount.simple (Hpoly p q s) := by
  ext v
  simp only [simpleRoots, RootCount.simple, Set.mem_setOf_eq, eval_Hpoly, eval_deriv_Hpoly]

open Polynomial in
lemma Hpoly_ne_zero_of_s (p q s : K) (hs : s ≠ 0) : Hpoly p q s ≠ 0 := by
  intro h
  have := natDegree_cubic (a := s) (b := (2 : K)) (c := -q) (d := 2*p) hs
  have h' : natDegree (Hpoly p q s) = 3 := this
  rw [h] at h'
  simp at h'

open Polynomial in
lemma Hpoly_ne_zero_of_zero (p q : K) : Hpoly p q 0 ≠ 0 := by
  intro h
  have e : Hpoly p q 0 = C (2 : K) * X^2 + C (-q) * X + C (2*p) := by simp [Hpoly]
  have := natDegree_quadratic (a := (2 : K)) (b := -q) (c := 2*p) (by norm_num)
  rw [← e, h] at this
  simp at this

open Polynomial in
lemma Hpoly_natDegree_cubic (p q s : K) (hs : s ≠ 0) : (Hpoly p q s).natDegree = 3 :=
  natDegree_cubic (a := s) (b := (2 : K)) (c := -q) (d := 2*p) hs

open Polynomial in
lemma Hpoly_natDegree_quad (p q : K) : (Hpoly p q 0).natDegree = 2 := by
  have e : Hpoly p q 0 = C (2 : K) * X^2 + C (-q) * X + C (2*p) := by simp [Hpoly]
  rw [e]
  exact natDegree_quadratic (a := (2 : K)) (b := -q) (c := 2*p) (by norm_num)

variable [IsAlgClosed K]

lemma simpleRoots_finite (p q s : K) (h : Hpoly p q s ≠ 0) : (simpleRoots p q s).Finite := by
  classical
  rw [simpleRoots_eq, RootCount.simple_eq_filter _ h]
  exact Finset.finite_toSet _

lemma ncard_A (p q s : K) :
    {w | w ∈ fibre p q s ∧ w.1 ≠ 0}.ncard = (simpleRoots p q s).ncard := by
  rw [fibre_pos]
  exact (pt_injOn p q s).ncard_image

/-- **Paper 03.** Every fibre of the map has exactly `0`, `1` or `3` points
(`K` algebraically closed of characteristic zero). -/
theorem fibre_ncard (p q s : K) :
    (fibre p q s).ncard = 0 ∨ (fibre p q s).ncard = 1 ∨ (fibre p q s).ncard = 3 := by
  have hsplit : fibre p q s = {w | w ∈ fibre p q s ∧ w.1 ≠ 0} ∪ {w | w ∈ fibre p q s ∧ w.1 = 0} := by
    ext w; simp only [Set.mem_union, Set.mem_setOf_eq]; tauto
  have hdisj : Disjoint {w | w ∈ fibre p q s ∧ w.1 ≠ 0} {w | w ∈ fibre p q s ∧ w.1 = 0} := by
    rw [Set.disjoint_left]; rintro w ⟨_, h1⟩ ⟨_, h2⟩; exact h1 h2
  by_cases hs : s = 0
  · subst hs
    have hne := Hpoly_ne_zero_of_zero p q
    have hfin : (simpleRoots p q 0).Finite := simpleRoots_finite p q 0 hne
    have hA : {w | w ∈ fibre p q (0 : K) ∧ w.1 ≠ 0}.Finite := by
      rw [fibre_pos]; exact hfin.image _
    have hB := fibre_zero_of_eq p q
    have hBf : {w | w ∈ fibre p q (0 : K) ∧ w.1 = 0}.Finite := by rw [hB]; exact Set.finite_singleton _
    rw [hsplit, Set.ncard_union_eq hdisj hA hBf, ncard_A, hB, Set.ncard_singleton]
    rw [simpleRoots_eq]
    rcases RootCount.simple_card_quad _ hne (Hpoly_natDegree_quad p q) with h | h <;> rw [h] <;> simp
  · have hne := Hpoly_ne_zero_of_s p q s hs
    have hfin : (simpleRoots p q s).Finite := simpleRoots_finite p q s hne
    have hA : {w | w ∈ fibre p q s ∧ w.1 ≠ 0}.Finite := by
      rw [fibre_pos]; exact hfin.image _
    have hB := fibre_zero_of_ne p q s hs
    rw [hsplit, hB, Set.union_empty, ncard_A, simpleRoots_eq]
    exact RootCount.simple_card_cubic _ hne (Hpoly_natDegree_cubic p q s hs)

/-- **Paper 03 (finiteness).** Every fibre is finite (so `ncard` in `fibre_ncard` is the true cardinality). -/
theorem fibre_finite (p q s : K) : (fibre p q s).Finite := by
  have hsplit : fibre p q s = {w | w ∈ fibre p q s ∧ w.1 ≠ 0} ∪ {w | w ∈ fibre p q s ∧ w.1 = 0} := by
    ext w; simp only [Set.mem_union, Set.mem_setOf_eq]; tauto
  by_cases hs : s = 0
  · subst hs
    have hne := Hpoly_ne_zero_of_zero p q
    have hfin : (simpleRoots p q 0).Finite := simpleRoots_finite p q 0 hne
    have hA : {w | w ∈ fibre p q (0 : K) ∧ w.1 ≠ 0}.Finite := by
      rw [fibre_pos]; exact hfin.image _
    have hB := fibre_zero_of_eq p q
    have hBf : {w | w ∈ fibre p q (0 : K) ∧ w.1 = 0}.Finite := by rw [hB]; exact Set.finite_singleton _
    rw [hsplit]; exact hA.union hBf
  · have hne := Hpoly_ne_zero_of_s p q s hs
    have hfin : (simpleRoots p q s).Finite := simpleRoots_finite p q s hne
    have hA : {w | w ∈ fibre p q s ∧ w.1 ≠ 0}.Finite := by
      rw [fibre_pos]; exact hfin.image _
    have hB := fibre_zero_of_ne p q s hs
    rw [hsplit, hB, Set.union_empty]; exact hA

end AlpogeFibres

#print axioms AlpogeFibres.fibre_pos
#print axioms AlpogeFibres.pt_injOn
#print axioms AlpogeFibres.fibre_zero_of_ne
#print axioms AlpogeFibres.fibre_zero_of_eq
#print axioms AlpogeFibres.not_mem_image_iff
#print axioms RootCount.simple_card_cubic
#print axioms RootCount.simple_card_quad
#print axioms AlpogeFibres.fibre_ncard
#print axioms AlpogeFibres.fibre_finite
#print axioms RootCount.simple_finite
