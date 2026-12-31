/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_count`, Prove2Me theorem eee06e2a-54d0-5a3f-8b8e-a3b8770351d4
  https://prove2.me/theorems/eee06e2a-54d0-5a3f-8b8e-a3b8770351d4
Submission 5aa6cdde-796d-4ada-9017-dc0dacfbb3ae by vincentmele,
  submitted 2026-12-30 01:01 UTC, accepted 2026-12-30 01:03 UTC.
Statement by vincentmele, published 2026-12-30 00:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_count`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# The number of subsets with at most `m` elements

`Σ_{j ≤ m} C(n, j) ≤ Σ_{j ≤ m} C(m, j) n^j = (n + 1)^m`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_count {α : Type*} [DecidableEq α] (s : Finset α) (m : ℕ) :
    ((s.powerset.filter fun T => T.card ≤ m).card : ℝ) ≤ ((s.card : ℝ) + 1) ^ m := by
  classical
  have hmaps : ((s.powerset.filter fun T => T.card ≤ m : Finset (Finset α)) : Set (Finset α)).MapsTo
      (fun T => T.card) (Finset.range (m + 1)) := by
    intro T hT
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hT
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hT.2)
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ j ∈ Finset.range (m + 1),
      ((s.powerset.filter fun T => T.card ≤ m).filter fun T => T.card = j) = s.powersetCard j := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hjm⟩, h3⟩
  rw [Finset.sum_congr rfl (fun j hj => by rw [hfib j hj])] at h
  have hadd := add_pow (s.card : ℝ) 1 m
  simp only [one_pow, mul_one] at hadd
  rw [h, hadd]
  push_cast
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.card_powersetCard]
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h1 : ((s.card.choose j : ℕ) : ℝ) ≤ (s.card : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow _ _
  have h2 : (1 : ℝ) ≤ (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjm
  calc ((s.card.choose j : ℕ) : ℝ) ≤ (s.card : ℝ) ^ j := h1
    _ = (s.card : ℝ) ^ j * 1 := (mul_one _).symm
    _ ≤ (s.card : ℝ) ^ j * (m.choose j : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
