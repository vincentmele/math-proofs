/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_every_b`, Prove2Me theorem 1d95a077-c575-5c7c-b040-0f671949140d
  https://prove2.me/theorems/1d95a077-c575-5c7c-b040-0f671949140d
Submission 111bb74e-c692-4ca0-855a-8603b83bfdb9 by vincentmele,
  submitted 2026-12-30 18:32 UTC, accepted 2026-12-30 18:34 UTC.
Statement by vincentmele, published 2026-12-30 18:00 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_every_b`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelSq
import Theorems.Thm_LarsenShiftedCarmichael_thm_every_odd_b
import Theorems.Thm_ABCarmichael_classification

open LarsenShiftedCarmichael

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_every_b (a b : ℤ) (ha : a = 1 ∨ a = -1) :
    {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs}.Infinite ↔ Odd b := by
  constructor
  · intro hinf
    by_contra hodd
    obtain ⟨n, hn, hcop⟩ := hinf.nonempty
    have hev : Even b := by simpa using hodd
    by_cases hb0 : b = 0
    · subst hb0
      have : n = 1 := by simpa using hcop
      have := hn.1
      omega
    · exact (ABCarmichael.classification.1 a b (by rcases ha with rfl | rfl <;> norm_num) hb0
        (by rcases ha with rfl | rfl <;> decide) hev n hn) hcop
  · intro hb
    have hmain := thm_every_odd_b a b ha hb
    intro hfin
    set F := {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs}.ncard with hF
    obtain ⟨x₀, hx₀⟩ := hmain (1 / 216) (by norm_num)
    set x : ℝ := max x₀ (((F : ℝ) + 1) ^ 216) with hx
    have hxx₀ : x₀ ≤ x := le_max_left _ _
    have hxF : ((F : ℝ) + 1) ^ 216 ≤ x := le_max_right _ _
    have h1 := hx₀ x hxx₀
    have hcnt : ABCarmichael.countPrimeTo a b (2 * b) x ≤ F := by
      unfold ABCarmichael.countPrimeTo
      refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ hfin)
      rintro n ⟨h1, h2, -⟩
      refine ⟨h1, ?_⟩
      rw [Int.natAbs_mul] at h2
      exact Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h2
    have hexp : (1 : ℝ) / 108 - 1 / 216 = ((216 : ℕ) : ℝ)⁻¹ := by norm_num
    have h2 : (F : ℝ) + 1 ≤ x ^ ((1 : ℝ) / 108 - 1 / 216) := by
      rw [hexp]
      calc (F : ℝ) + 1 = (((F : ℝ) + 1) ^ 216) ^ ((216 : ℕ) : ℝ)⁻¹ :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ x ^ ((216 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hxF (by positivity)
    linarith
