/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246g_l2_jr_formula`, Prove2Me theorem 983acd17-f0ad-5696-a640-b3130863b53f
  https://prove2.me/theorems/983acd17-f0ad-5696-a640-b3130863b53f
Submission 46d489b8-940e-4731-bd28-b995c33ce906 by vincentmele,
  submitted 2026-12-29 17:47 UTC, accepted 2026-12-29 17:48 UTC.
Statement by vincentmele, published 2026-12-29 17:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_jr_formula`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42


namespace L2Aux

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- Below the argument `2` the upper delay step is just its initial constant. -/
private lemma step_false_le_two (A : ℝ) (m : ℕ) {s : ℝ} (hs : s ≤ 2) : delayStep A m false s = A := by
  cases m with
  | zero => simp [delayStep, delayInitial]
  | succ n =>
    have : max 2 s = 2 := max_eq_left hs
    simp [delayStep, delayInitial, this]

private lemma step_true (A : ℝ) (n : ℕ) {u : ℝ} (h2 : 2 ≤ u) (h3 : u ≤ 3) :
    delayStep A (n + 1) true u = A * Real.log (u - 1) := by
  have hmax : max 2 u = u := max_eq_right h2
  have key : ∀ t ∈ Set.uIcc (2 : ℝ) u, delayStep A n false (t - 1) / max 1 (t - 1) = A * (t - 1)⁻¹ := by
    intro t ht
    rw [Set.uIcc_of_le h2] at ht
    have h1 : 1 ≤ t - 1 := by linarith [ht.1]
    rw [step_false_le_two A n (by linarith [ht.2]), max_eq_right h1, div_eq_mul_inv]
  simp only [delayStep, delayInitial, if_true, zero_add, hmax, Bool.not_true]
  rw [intervalIntegral.integral_congr key]
  rw [intervalIntegral.integral_const_mul]
  have : ∫ t in (2 : ℝ)..u, (t - 1)⁻¹ = Real.log (u - 1) := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => t⁻¹) 1]
    rw [integral_inv_of_pos (by norm_num) (by linarith)]
    norm_num
  rw [this]

end L2Aux

open L2Aux Filter
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_jr_formula (t : ℝ) (h2 : 2 ≤ t) (h3 : t ≤ 3) :
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (t - 1) / t := by
  have hceil : 2 ≤ ⌈t⌉₊ := by
    have : (2 : ℝ) ≤ ⌈t⌉₊ := h2.trans (Nat.le_ceil t)
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n, ⌈t⌉₊ = n + 1 := ⟨⌈t⌉₊ - 1, by omega⟩
  unfold jr1965f delayFunction delayWeight
  rw [hn, step_true _ n h2 h3]
  unfold jr1965DelayConstant
  ring
