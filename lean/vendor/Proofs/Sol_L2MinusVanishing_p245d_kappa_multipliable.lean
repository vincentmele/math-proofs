/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245d_kappa_multipliable`, Prove2Me theorem c582f877-436b-5940-8293-9ba58f281163
  https://prove2.me/theorems/c582f877-436b-5940-8293-9ba58f281163
Submission 7f9c29fa-ed58-42df-8599-9fe38e961930 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC.
Statement by vincentmele, published 2026-12-27 01:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245d_kappa_multipliable`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245d_kappa_multipliable :
    Multipliable (fun ℓ : ℕ => if ℓ.Prime ∧ 5 ≤ ℓ then
      (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) - 3) / ((ℓ : ℝ) - 1) ^ 3 else 1) := by
  set g : ℕ → ℝ := fun ℓ => if ℓ.Prime ∧ 5 ≤ ℓ then -((3 * (ℓ : ℝ) - 1) / ((ℓ : ℝ) - 1) ^ 3) else 0
    with hg
  have hsum : Summable g := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ => 6 * (1 / (n : ℝ) ^ 2))
      ((Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left 6) ?_
    intro ℓ
    by_cases h : ℓ.Prime ∧ 5 ≤ ℓ
    · simp only [hg, if_pos h, norm_neg]
      have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast h.2
      have hpos : 0 < (ℓ : ℝ) - 1 := by linarith
      have h3 : 0 ≤ 3 * (ℓ : ℝ) - 1 := by linarith
      have hl2 : (0 : ℝ) < (ℓ : ℝ) ^ 2 := pow_pos (by linarith) 2
      rw [Real.norm_of_nonneg (div_nonneg h3 (pow_nonneg hpos.le 3)), mul_one_div,
        div_le_div_iff₀ (pow_pos hpos 3) hl2]
      nlinarith [sq_nonneg (ℓ : ℝ), mul_nonneg (sq_nonneg (ℓ : ℝ)) (sub_nonneg.2 h5)]
    · simp only [hg, if_neg h, norm_zero]
      positivity
  have hm := Real.multipliable_one_add_of_summable hsum
  convert hm using 1
  funext ℓ
  by_cases h : ℓ.Prime ∧ 5 ≤ ℓ
  · simp only [hg, if_pos h]
    have h5 : (5 : ℝ) ≤ ℓ := by exact_mod_cast h.2
    have hpos : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · simp [hg, h]
