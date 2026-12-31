/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_locprod`, Prove2Me theorem a77d9fc7-6501-50e3-992e-95d5dd195d26
  https://prove2.me/theorems/a77d9fc7-6501-50e3-992e-95d5dd195d26
Submission 528c48b8-9ecd-4544-8ea0-3d13523e6618 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:28 UTC.
Statement by vincentmele, published 2026-12-29 18:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_locprod`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_MertensTheorems_mertens_second

/-!
The dimension-one local product bound for the density `ν(2) = 1/2`, `ν(p) = 1/(p - 1)` (`p ≥ 3`), from
Mertens' second theorem in its sharp form (`MertensTheorems.mertens_second`).
-/

open Finset Real

namespace LarsenShiftedCarmichael.P246pLoc

/-- The density at a prime. -/
private noncomputable def nuL (p : ℕ) : ℝ := if p = 2 then (1 / 2 : ℝ) else 1 / ((p : ℝ) - 1)

private theorem one_sub_nu_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - nuL p := by
  unfold nuL
  by_cases h2 : p = 2
  · rw [if_pos h2]; norm_num
  · rw [if_neg h2]
    have hp3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    rw [sub_pos, div_lt_one (by linarith)]
    linarith

private theorem one_sub_nu_le {p : ℕ} (hp : p.Prime) : 1 - nuL p ≤ 1 := by
  unfold nuL
  by_cases h2 : p = 2
  · rw [if_pos h2]; norm_num
  · rw [if_neg h2]
    have hp3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    have : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg <;> linarith
    linarith

private theorem log_factor_le {p : ℕ} (hp : p.Prime) :
    Real.log (1 - nuL p)⁻¹ ≤ 1 / (p : ℝ) + 6 / (p : ℝ) ^ 2 := by
  unfold nuL
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos rfl]
    have := Real.log_two_lt_d9
    have e : ((1 : ℝ) - 1 / 2)⁻¹ = 2 := by norm_num
    rw [e]
    norm_num at this ⊢
    linarith
  · rw [if_neg h2]
    have hp3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    have e : (1 - 1 / ((p : ℝ) - 1))⁻¹ = 1 + 1 / ((p : ℝ) - 2) := by
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2' : (p : ℝ) - 2 ≠ 0 := by linarith
      have e1 : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
        field_simp; ring
      have e2 : 1 + 1 / ((p : ℝ) - 2) = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        field_simp; ring
      rw [e1, inv_div, e2]
    rw [e]
    have hl := Real.log_le_sub_one_of_pos (x := 1 + 1 / ((p : ℝ) - 2))
      (by have : 0 < 1 / ((p : ℝ) - 2) := by apply div_pos <;> linarith
          linarith)
    have hb : 1 / ((p : ℝ) - 2) ≤ 1 / (p : ℝ) + 6 / (p : ℝ) ^ 2 := by
      have hp0 : (0 : ℝ) < p := by linarith
      have hq : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hq (by positivity)]
      nlinarith
    linarith

private theorem log_nonneg_factor {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log (1 - nuL p)⁻¹ := by
  apply Real.log_nonneg
  rw [one_le_inv₀ (one_sub_nu_pos hp)]
  exact one_sub_nu_le hp

/-- `exp u ≤ 1 + u exp u` for every real `u`. -/
private theorem exp_le_one_add (u : ℝ) : Real.exp u ≤ 1 + u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos u
  nlinarith

end LarsenShiftedCarmichael.P246pLoc

open LarsenShiftedCarmichael.P246pLoc

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_locprod :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) → ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
      ∏ p ∈ s.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
          (1 - (if p = 2 then (1 / 2 : ℝ) else 1 / ((p : ℝ) - 1)))⁻¹ ≤
        Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) := by
  obtain ⟨M, C, hC, hM⟩ := MertensTheorems.mertens_second
  set c : ℝ := 2 * C + 13 with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  refine ⟨max 2 (c * Real.exp (c / Real.log 2)), le_max_left _ _, ?_⟩
  intro s hs z₁ z₂ hz₁ hz₁₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlz₁ : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlz₁' : Real.log 2 ≤ Real.log z₁ := Real.log_le_log (by norm_num) hz₁
  have hlz₂ : Real.log z₁ ≤ Real.log z₂ := Real.log_le_log (by linarith) hz₁₂
  set m₁ := ⌈z₁⌉₊ with hm₁
  set m₂ := ⌊z₂⌋₊ with hm₂
  set F := (Finset.Icc m₁ m₂).filter Nat.Prime with hF
  -- the product is `exp` of a sum of logarithms
  have hprod : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) →
      ∏ p ∈ t, (1 - (if p = 2 then (1 / 2 : ℝ) else 1 / ((p : ℝ) - 1)))⁻¹ =
        Real.exp (∑ p ∈ t, Real.log (1 - nuL p)⁻¹) := by
    intro t ht
    rw [Real.exp_sum]
    apply prod_congr rfl
    intro p hp
    rw [Real.exp_log (inv_pos.2 (one_sub_nu_pos (ht p hp)))]
    rfl
  have hsubF : s.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) ⊆ F := by
    intro p hp
    rw [mem_filter] at hp
    rw [hF, mem_filter, mem_Icc]
    refine ⟨⟨Nat.ceil_le.2 hp.2.1, Nat.le_floor hp.2.2.le⟩, hs p hp.1⟩
  have hFprime : ∀ p ∈ F, p.Prime := fun p hp => (mem_filter.1 hp).2
  rw [hprod _ (fun p hp => hs p (mem_filter.1 hp).1)]
  -- bound the sum of logarithms
  have hsum1 : ∑ p ∈ s.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂), Real.log (1 - nuL p)⁻¹ ≤
      ∑ p ∈ F, Real.log (1 - nuL p)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsubF (fun p hp _ => log_nonneg_factor (hFprime p hp))
  have hsum2 : ∑ p ∈ F, Real.log (1 - nuL p)⁻¹ ≤
      ∑ p ∈ F, (1 / (p : ℝ)) + 6 * ∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹ := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have := log_factor_le (hFprime p hp)
    have e : 6 / (p : ℝ) ^ 2 = 6 * ((p : ℝ) ^ 2)⁻¹ := by rw [div_eq_mul_inv]
    linarith
  -- the sum of `1/p²`
  have hm₁z : z₁ ≤ (m₁ : ℝ) := Nat.le_ceil z₁
  have hm₁2 : 2 ≤ m₁ := by
    have : (2 : ℝ) ≤ m₁ := le_trans hz₁ hm₁z
    exact_mod_cast this
  have hsq : ∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / Real.log z₁ := by
    have h1 : ∑ p ∈ F, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo (m₁ - 1) (m₂ + 1), ((i : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [hF, mem_filter, mem_Icc] at hp
        rw [mem_Ioo]; omega
      · intro i _ _; positivity
    have h2 := sum_Ioo_inv_sq_le (α := ℝ) (m₁ - 1) (m₂ + 1)
    have h3 : ((m₁ - 1 : ℕ) : ℝ) + 1 = m₁ := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h3] at h2
    have h4 : 2 / (m₁ : ℝ) ≤ 2 / Real.log z₁ := by
      apply div_le_div_of_nonneg_left (by norm_num) hlz₁
      have := Real.log_le_sub_one_of_pos (show 0 < z₁ by linarith)
      linarith
    linarith
  -- the sum of `1/p`, by Mertens' second theorem
  have hrec : ∑ p ∈ F, (1 / (p : ℝ)) ≤
      Real.log (Real.log z₂) - Real.log (Real.log z₁) + (2 * C + 1) / Real.log z₁ := by
    by_cases hmm : m₁ ≤ m₂
    · have hm₂2 : 2 ≤ m₂ := le_trans hm₁2 hmm
      have hsplit : ∑ p ∈ (Finset.range (m₂ + 1)).filter Nat.Prime, (1 : ℝ) / p =
          ∑ p ∈ (Finset.range m₁).filter Nat.Prime, (1 : ℝ) / p + ∑ p ∈ F, (1 / (p : ℝ)) := by
        rw [hF, ← sum_union]
        · congr 1
          ext p
          simp only [mem_filter, mem_range, mem_union, mem_Icc]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases h : p < m₁
            · exact Or.inl ⟨h, h2⟩
            · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, h3⟩
        · rw [disjoint_left]
          intro p h1 h2
          simp only [mem_filter, mem_range, mem_Icc] at h1 h2
          omega
      have hm1 : ∑ p ∈ (Finset.range (m₁ + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
          ∑ p ∈ (Finset.range m₁).filter Nat.Prime, (1 : ℝ) / p + 1 / (m₁ : ℝ) := by
        rw [Finset.range_add_one, filter_insert]
        split_ifs with hpr
        · rw [sum_insert (by simp)]
          linarith
        · have : (0 : ℝ) ≤ 1 / (m₁ : ℝ) := by positivity
          linarith
      have hA := hM m₂ hm₂2
      have hB := hM m₁ hm₁2
      have hlm₁ : Real.log z₁ ≤ Real.log m₁ := Real.log_le_log (by linarith) hm₁z
      have hlm₂ : Real.log m₁ ≤ Real.log m₂ :=
        Real.log_le_log (by positivity) (by exact_mod_cast hmm)
      have hm₂z : (m₂ : ℝ) ≤ z₂ := Nat.floor_le (by linarith)
      have hlm₂z : Real.log m₂ ≤ Real.log z₂ := Real.log_le_log (by positivity) hm₂z
      have hll₁ : Real.log (Real.log z₁) ≤ Real.log (Real.log m₁) := Real.log_le_log hlz₁ hlm₁
      have hll₂ : Real.log (Real.log m₂) ≤ Real.log (Real.log z₂) :=
        Real.log_le_log (by linarith) hlm₂z
      have hC1 : C / Real.log m₁ ≤ C / Real.log z₁ := div_le_div_of_nonneg_left hC hlz₁ hlm₁
      have hC2 : C / Real.log m₂ ≤ C / Real.log z₁ :=
        div_le_div_of_nonneg_left hC hlz₁ (le_trans hlm₁ hlm₂)
      have h1m : 1 / (m₁ : ℝ) ≤ 1 / Real.log z₁ := by
        apply div_le_div_of_nonneg_left (by norm_num) hlz₁
        have := Real.log_le_sub_one_of_pos (show 0 < z₁ by linarith)
        linarith
      have e : (2 * C + 1) / Real.log z₁ = C / Real.log z₁ + C / Real.log z₁ + 1 / Real.log z₁ := by
        ring
      rw [abs_le] at hA hB
      linarith
    · have hFe : F = ∅ := by
        rw [hF]
        apply filter_eq_empty_iff.2
        intro p hp
        rw [mem_Icc] at hp
        omega
      rw [hFe, sum_empty]
      have : Real.log (Real.log z₁) ≤ Real.log (Real.log z₂) := Real.log_le_log hlz₁ hlz₂
      have : 0 ≤ (2 * C + 1) / Real.log z₁ := by apply div_nonneg <;> linarith
      linarith
  -- assemble
  have htot : ∑ p ∈ s.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂), Real.log (1 - nuL p)⁻¹ ≤
      Real.log (Real.log z₂ / Real.log z₁) + c / Real.log z₁ := by
    rw [Real.log_div (by linarith) (by linarith)]
    have e : c / Real.log z₁ = (2 * C + 1) / Real.log z₁ + 6 * (2 / Real.log z₁) := by
      rw [hc]; ring
    linarith
  have hu : c / Real.log z₁ ≤ c / Real.log 2 := div_le_div_of_nonneg_left hc0 hlog2 hlz₁'
  have hu0 : 0 ≤ c / Real.log z₁ := div_nonneg hc0 hlz₁.le
  have hratio : 0 < Real.log z₂ / Real.log z₁ := div_pos (by linarith) hlz₁
  calc Real.exp (∑ p ∈ s.filter (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂), Real.log (1 - nuL p)⁻¹)
      ≤ Real.exp (Real.log (Real.log z₂ / Real.log z₁) + c / Real.log z₁) := Real.exp_le_exp.2 htot
    _ = Real.log z₂ / Real.log z₁ * Real.exp (c / Real.log z₁) := by
        rw [Real.exp_add, Real.exp_log hratio]
    _ ≤ Real.log z₂ / Real.log z₁ *
          (1 + max 2 (c * Real.exp (c / Real.log 2)) / Real.log z₁) := by
        apply mul_le_mul_of_nonneg_left _ hratio.le
        have h1 := exp_le_one_add (c / Real.log z₁)
        have h2 : c / Real.log z₁ * Real.exp (c / Real.log z₁) ≤
            c / Real.log z₁ * Real.exp (c / Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hu) hu0
        have h3 : c / Real.log z₁ * Real.exp (c / Real.log 2) ≤
            max 2 (c * Real.exp (c / Real.log 2)) / Real.log z₁ := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (le_max_right _ _) hlz₁.le
        linarith
