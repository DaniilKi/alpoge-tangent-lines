/-
  GaoExtra.lean -- small arithmetic facts used in the revised Sections 4 and 5a (Theorem B(1'), Theorem F) of
  "Fibre cardinalities of Gao's Keller-type maps".  Hardening pass, 6 December 2026.
  No sorry, no native_decide, no new axioms.

  PAPER STATEMENTS COVERED
    * `derangements_5/12/13`, `density_5/12/13`   D_5 = 44, D_12 = 176214841, D_13 = 2290792932 and the reduced
                                                 fractions 11/30, 16019531/43545600, 63633137/172972800   (Theorem F)
    * `F4_target`        the F4 target (1,-8/9,-2/3,16/9) has (A,B,D) = (0,0,0), i.e. P = s^5+s^4+6           (Theorem F(1))
    * `deg13_target`     the degree-13 target (1,10/3,9/5,-7/3,14/5) has (u,v,w,z) = (0,0,1,1)                (Theorem F(3))
    * `third_identity`   (H^2+240tK)^2 = 57600 t^2 (K^2 - H^2 U) + H^2 (H^2 + 480tK + 57600 t^2 U);
                         with R = K^2 - H^2 U and -120 R' = H M (GaoF5.R'_factor) this is Lemma 4.2(iii)
  TRUST BOUNDARY.  Only these numerical facts.  The Galois groups, the Frobenius cycle types, the discriminants and
  the Chebotarev densities of Theorem F are NOT formalised (exact Python: checks/h_monodromy.py).
-/
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem derangements_5 : numDerangements 5 = 44 := by
  simp [numDerangements]

theorem derangements_12 : numDerangements 12 = 176214841 := by
  simp [numDerangements]

theorem derangements_13 : numDerangements 13 = 2290792932 := by
  simp [numDerangements]

theorem density_5 : (44 : ℚ) / (Nat.factorial 5 : ℚ) = 11 / 30 := by
  norm_num [Nat.factorial]

theorem density_12 : (176214841 : ℚ) / (Nat.factorial 12 : ℚ) = 16019531 / 43545600 := by
  norm_num [Nat.factorial]

theorem density_13 : (2290792932 : ℚ) / (Nat.factorial 13 : ℚ) = 63633137 / 172972800 := by
  norm_num [Nat.factorial]

/-- (A,B,D) = (4 + 9Y1/2, -6 - 9Y2, 9Y1 + 9Y3/2) vanishes at Y = (-8/9, -2/3, 16/9). -/
theorem F4_target :
    (4 + 9/2*(-8/9 : ℚ) = 0) ∧ (-6 - 9*(-2/3 : ℚ) = 0) ∧ (9*(-8/9 : ℚ) + 9/2*(16/9) = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- (u,v,w,z) = (3A-10, 9-5B, A+K, L0-B) at (A,B,K,L0) = (10/3, 9/5, -7/3, 14/5). -/
theorem deg13_target :
    (3*(10/3 : ℚ) - 10 = 0) ∧ (9 - 5*(9/5 : ℚ) = 0) ∧ ((10/3 : ℚ) + (-7/3) = 1) ∧ ((14/5 : ℚ) - 9/5 = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem third_identity {R : Type*} [CommRing R] (H K U t : R) :
    (H^2 + 240*t*K)^2 = 57600*t^2*(K^2 - H^2*U) + H^2*(H^2 + 480*t*K + 57600*t^2*U) := by
  ring

#print axioms derangements_5
#print axioms derangements_12
#print axioms derangements_13
#print axioms density_5
#print axioms density_12
#print axioms density_13
#print axioms F4_target
#print axioms deg13_target
#print axioms third_identity
