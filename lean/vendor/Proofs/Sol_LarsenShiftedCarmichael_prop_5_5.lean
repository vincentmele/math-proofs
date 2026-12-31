/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.prop_5_5`, Prove2Me theorem 5a9fc453-4a55-5271-b6ad-cf48e8a2b89c
  https://prove2.me/theorems/5a9fc453-4a55-5271-b6ad-cf48e8a2b89c
Submission b933a9a8-316d-433e-9efa-eec16c0076b8 by vincentmele,
  submitted 2026-12-30 05:55 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-27 17:54 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_prop_5_5_core
import Theorems.Thm_LarsenShiftedCarmichael_prop_5_5_sieve_counts
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_3_from_prop_4_1
import Theorems.Thm_LarsenShiftedCarmichael_prop_4_1_seeds

open LarsenShiftedCarmichael

/-- `P = 1` is an admissible multiplier for `(a, b)` when `b ∉ E` (Definition 1.2, last sentence). -/
private theorem p255_one_admissible (a b : ℤ) (hb : ¬ InE b) : AdmissibleMultiplier a b 1 := by
  have hM : multModulus a 1 = 1 := by simp [multModulus, lambdaA]
  have : Subsingleton (ZMod (multModulus a 1)) := by rw [hM]; infer_instance
  refine ⟨Nat.one_pos, squarefree_one, odd_one, by simp, ?_, ?_, ?_⟩
  · rw [hM]; simp
  · rw [Subsingleton.elim ((b : ZMod (multModulus a 1)) * (((1 : ℕ) : ZMod (multModulus a 1)))⁻¹) 1,
      orderOf_one]
    exact odd_one
  · simpa using hb

/-- the sieve counts give the two hypotheses of `prop_5_5_core` -/
private theorem p255_hyps (a b : ℤ) (T : ℕ)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n₂ : ℕ in Filter.atTop, (n₂ : ℝ) ^ (1 - ε) ≤ (P2set a T n₂).card)
    (h2 : ∀ᶠ n₂ : ℕ in Filter.atTop, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n₃ : ℕ in Filter.atTop, (n₃ : ℝ) ^ (1 - ε) ≤ (P3set a b T n₂ n₃).card) :
    Filter.Tendsto (fun n₂ => (P2set a T n₂).card) Filter.atTop Filter.atTop ∧
    (∀ᶠ n₂ in Filter.atTop, ∀ N : ℕ, ∃ n₃ : ℕ, N ≤ n₃ ∧ (P3set a b T n₂ n₃).Nonempty) := by
  refine ⟨?_, ?_⟩
  · refine Filter.tendsto_atTop.2 fun K => ?_
    filter_upwards [h1 (1 / 2) (by norm_num), Filter.eventually_ge_atTop (K ^ 2)] with n hn hK
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, ← Real.sqrt_eq_rpow] at hn
    have : (K : ℝ) ≤ Real.sqrt n := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast hK
    exact_mod_cast this.trans hn
  · filter_upwards [h2] with n hn N
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hn (1 / 2) (by norm_num))
    refine ⟨max N (max M 1), le_max_left _ _, ?_⟩
    have hle := hM (max N (max M 1)) ((le_max_left M 1).trans (le_max_right _ _))
    have h1' : (1 : ℝ) ≤ ((max N (max M 1) : ℕ) : ℝ) ^ ((1 : ℝ) - 1 / 2) := by
      apply Real.one_le_rpow _ (by norm_num)
      exact_mod_cast (le_max_right M 1).trans (le_max_right _ _)
    have hc : (0 : ℝ) < ((P3set a b T n (max N (max M 1))).card : ℝ) := lt_of_lt_of_le one_pos (h1'.trans hle)
    exact Finset.card_pos.1 (by exact_mod_cast hc)

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5 :
    ∃ T₀ : ℕ,
      (∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → ∀ T : ℕ, T₀ ≤ T → HypothesisLS a b T →
        ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ AdmissibleMultiplier a b (p₂ * p₃)) ∧
      ((∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → ∃ T : ℕ, T₀ ≤ T ∧ HypothesisLS a b T) →
        ∀ a b : ℤ, (a = 1 ∨ a = -1) → Odd b → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
          x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x) := by
  obtain ⟨T₀, hT₀⟩ := LarsenShiftedCarmichael.prop_5_5_sieve_counts
  have hA : ∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → ∀ T : ℕ, T₀ ≤ T → HypothesisLS a b T →
      ∃ p₂ p₃ : ℕ, p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ AdmissibleMultiplier a b (p₂ * p₃) := by
    intro a b ha hb T hT hLS
    obtain ⟨h1, h2⟩ := hT₀ T hT a b ha hb
    obtain ⟨hP₂, hP₃⟩ := p255_hyps a b T h1 h2
    exact LarsenShiftedCarmichael.prop_5_5_core a b ha hb T hLS hP₂ hP₃
  refine ⟨T₀, hA, fun hex a b ha hbo ε hε => ?_⟩
  refine LarsenShiftedCarmichael.thm_1_3_from_prop_4_1 LarsenShiftedCarmichael.prop_4_1_seeds a b ha hbo ?_ ε hε
  by_cases hE : InE b
  · obtain ⟨T, hT, hLS⟩ := hex a b ha hE
    obtain ⟨p₂, p₃, -, -, -, hadm⟩ := hA a b ha hE T hT hLS
    exact ⟨p₂ * p₃, hadm⟩
  · exact ⟨1, p255_one_admissible a b hE⟩
