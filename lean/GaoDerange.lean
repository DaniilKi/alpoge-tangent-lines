/-
  GaoDerange.lean -- the derangement number used in Theorem E(2) of "Fibre cardinalities of Gao's Keller-type maps".
  Hardening pass, 6 December 2026.  No sorry, no native_decide, no new axioms.
  PAPER STATEMENT: D_10 = 1334961 is the number of derangements of ten letters and D_10/10! = 16481/44800.
  TRUST BOUNDARY: only this count; the Chebotarev density statement itself is not formalised.
-/
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Tactic.NormNum

theorem numDerangements_ten : numDerangements 10 = 1334961 := by
  simp [numDerangements]

/-- the number of fixed-point-free permutations of a ten-element set -/
theorem card_derangements_ten : Fintype.card (derangements (Fin 10)) = 1334961 := by
  rw [card_derangements_fin_eq_numDerangements]; exact numDerangements_ten

theorem derangement_density : (1334961 : ℚ) / (Nat.factorial 10 : ℚ) = 16481 / 44800 := by
  norm_num [Nat.factorial]

#print axioms numDerangements_ten
#print axioms card_derangements_ten
#print axioms derangement_density
