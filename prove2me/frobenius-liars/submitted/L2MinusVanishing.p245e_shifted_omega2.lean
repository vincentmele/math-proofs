import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_hr_eq_3_2

open L2MinusVanishing

namespace P245Eo

/-- `log n ≤ 2 √n` -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have h := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 2 by norm_num)
  calc Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) := h
    _ = 2 * x ^ (1 / 2 : ℝ) := by field_simp

lemma summand_le {p : ℕ} (hp : 5 ≤ p) :
    Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 := log_le_two_sqrt hp0.le
  set r := (p : ℝ) ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hp0 _
  have h2 : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * r := by
    rw [hr, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
  rw [h2]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  have : 4 * ((p : ℝ) * r)⁻¹ * ((p : ℝ) * ((p : ℝ) - 1)) = 4 * ((p : ℝ) - 1) / r := by
    field_simp
  rw [this, le_div_iff₀ hr0]
  have hrr : r * r = p := by
    rw [hr, ← Real.rpow_add hp0]; norm_num
  nlinarith

lemma term_le (p : ℕ) (hp : p.Prime) :
    omegaShifted p * Real.log p / p ≤ 2 * (Real.log p / p) + 8 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hnn : 0 ≤ ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
  by_cases h5 : 5 ≤ p
  · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
    have h1 := summand_le h5
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have e : omegaShifted p * Real.log p / p = 2 * (Real.log p / p) + 2 * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      unfold omegaShifted
      rw [if_pos h5]
      field_simp
      ring
    rw [e]
    linarith
  · have : omegaShifted p = 0 := by unfold omegaShifted; rw [if_neg h5]
    rw [this]
    have : 0 ≤ Real.log p / p := div_nonneg hlog hp0.le
    simp only [zero_mul, zero_div]
    positivity

end P245Eo

open P245Eo in
theorem solution : ∃ A₂ : ℝ, 1 ≤ A₂ ∧ Omega2 omegaShifted 2 A₂ := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  set S := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  refine ⟨3 + 8 * S, by linarith, ?_⟩
  intro w z hw hwz
  classical
  set F := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) with hF
  have hz0 : 0 < z := by linarith
  have h1 : ∑ p ∈ F, Real.log p / p ≤ Real.log z - Real.log w + 1 := by
    have h := L2MinusVanishing.hr_eq_3_2 w z hw hwz
    rw [Real.log_div hz0.ne' (by linarith)] at h
    refine le_trans ?_ h
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hp' := Finset.mem_filter.1 hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp'.2.1.one_le, Nat.le_floor hp'.2.2.2.le⟩, hp'.2.1, hp'.2.2.1⟩
    · intro p hp _
      simp only [Finset.mem_filter] at hp
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)) (by positivity)
  have h2 : ∑ p ∈ F, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ S := by
    calc ∑ p ∈ F, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ ∑ p ∈ Finset.range ⌈z⌉₊, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _; positivity
      _ ≤ S := hsum.sum_le_tsum _ (fun n _ => by positivity)
  calc ∑ p ∈ F, omegaShifted p * Real.log p / p
      ≤ ∑ p ∈ F, (2 * (Real.log p / p) + 8 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        Finset.sum_le_sum fun p hp => term_le p (Finset.mem_filter.1 hp).2.1
    _ = 2 * ∑ p ∈ F, Real.log p / p + 8 * ∑ p ∈ F, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (Real.log z - Real.log w + 1) + 8 * S := by linarith
    _ = 2 * Real.log (z / w) + (2 + 8 * S) := by
        rw [Real.log_div hz0.ne' (by linarith)]; ring
    _ ≤ 2 * Real.log (z / w) + (3 + 8 * S) := by linarith
