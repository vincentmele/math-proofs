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

theorem solution (t : ℝ) (h2 : 2 ≤ t) (h3 : t ≤ 3) :
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f t = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (t - 1) / t := by
  have hceil : 2 ≤ ⌈t⌉₊ := by
    have : (2 : ℝ) ≤ ⌈t⌉₊ := h2.trans (Nat.le_ceil t)
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n, ⌈t⌉₊ = n + 1 := ⟨⌈t⌉₊ - 1, by omega⟩
  unfold jr1965f delayFunction delayWeight
  rw [hn, step_true _ n h2 h3]
  unfold jr1965DelayConstant
  ring
