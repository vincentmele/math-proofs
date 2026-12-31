import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! Double counting of bad pairs. If every pair `(k₁, k₂) ∈ K₁ × K₂` had `k₂ ∈ E₁ k₁` or `k₁ ∈ E₂ k₂`, then
`|K₁||K₂| = ∑_{k₁} ∑_{k₂} 1 ≤ ∑_{k₁} ∑_{k₂} ([k₂ ∈ E₁ k₁] + [k₁ ∈ E₂ k₂])
 = ∑_{k₁} |E₁ k₁ ∩ K₂| + ∑_{k₂} |E₂ k₂ ∩ K₁| ≤ |K₁| e₁ + |K₂| e₂`, contradicting `hbig`. -/

theorem solution (K₁ K₂ : Finset ℕ) (E₁ : ℕ → Finset ℕ) (E₂ : ℕ → Finset ℕ) (e₁ e₂ : ℝ)
    (hE₁ : ∀ k₁ ∈ K₁, ((E₁ k₁ ∩ K₂).card : ℝ) ≤ e₁) (hE₂ : ∀ k₂ ∈ K₂, ((E₂ k₂ ∩ K₁).card : ℝ) ≤ e₂)
    (hbig : (K₁.card : ℝ) * e₁ + (K₂.card : ℝ) * e₂ < (K₁.card : ℝ) * K₂.card) :
    ∃ k₁ ∈ K₁, ∃ k₂ ∈ K₂, k₂ ∉ E₁ k₁ ∧ k₁ ∉ E₂ k₂ := by
  classical
  by_contra hcon
  push_neg at hcon
  have key : ∀ k₁ ∈ K₁, ∀ k₂ ∈ K₂,
      (1 : ℝ) ≤ (if k₂ ∈ E₁ k₁ then (1 : ℝ) else 0) + (if k₁ ∈ E₂ k₂ then (1 : ℝ) else 0) := by
    intro k₁ hk₁ k₂ hk₂
    by_cases h : k₂ ∈ E₁ k₁
    · rw [if_pos h]
      split_ifs <;> norm_num
    · rw [if_neg h, if_pos (hcon k₁ hk₁ k₂ hk₂ h)]
      norm_num
  have h1 : (K₁.card : ℝ) * K₂.card ≤ ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂,
      ((if k₂ ∈ E₁ k₁ then (1 : ℝ) else 0) + (if k₁ ∈ E₂ k₂ then (1 : ℝ) else 0)) := by
    have hc : (K₁.card : ℝ) * K₂.card = ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂, (1 : ℝ) := by
      simp
    rw [hc]
    apply Finset.sum_le_sum
    intro k₁ hk₁
    apply Finset.sum_le_sum
    intro k₂ hk₂
    exact key k₁ hk₁ k₂ hk₂
  have hsplit : ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂,
      ((if k₂ ∈ E₁ k₁ then (1 : ℝ) else 0) + (if k₁ ∈ E₂ k₂ then (1 : ℝ) else 0))
      = ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂, (if k₂ ∈ E₁ k₁ then (1 : ℝ) else 0)
        + ∑ k₂ ∈ K₂, ∑ k₁ ∈ K₁, (if k₁ ∈ E₂ k₂ then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm (s := K₂) (t := K₁) (f := fun k₂ k₁ => if k₁ ∈ E₂ k₂ then (1 : ℝ) else 0)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k₁ _
    rw [Finset.sum_add_distrib]
  have h2 : ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂, (if k₂ ∈ E₁ k₁ then (1 : ℝ) else 0) ≤ (K₁.card : ℝ) * e₁ := by
    calc ∑ k₁ ∈ K₁, ∑ k₂ ∈ K₂, (if k₂ ∈ E₁ k₁ then (1 : ℝ) else 0) ≤ ∑ _k₁ ∈ K₁, e₁ := by
          apply Finset.sum_le_sum
          intro k₁ hk₁
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
          exact hE₁ k₁ hk₁
      _ = (K₁.card : ℝ) * e₁ := by simp
  have h3 : ∑ k₂ ∈ K₂, ∑ k₁ ∈ K₁, (if k₁ ∈ E₂ k₂ then (1 : ℝ) else 0) ≤ (K₂.card : ℝ) * e₂ := by
    calc ∑ k₂ ∈ K₂, ∑ k₁ ∈ K₁, (if k₁ ∈ E₂ k₂ then (1 : ℝ) else 0) ≤ ∑ _k₂ ∈ K₂, e₂ := by
          apply Finset.sum_le_sum
          intro k₂ hk₂
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
          exact hE₂ k₂ hk₂
      _ = (K₂.card : ℝ) * e₂ := by simp
  linarith
