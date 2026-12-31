/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246q_hsum`, Prove2Me theorem 0c044bd0-f343-5211-80ee-e5ac06c88f18
  https://prove2.me/theorems/0c044bd0-f343-5211-80ee-e5ac06c88f18
Submission c8daf9cf-fd19-4e6c-95db-54ff49d4c2b1 by vincentmele,
  submitted 2026-12-29 21:43 UTC, accepted 2026-12-29 21:45 UTC.
Statement by vincentmele, published 2026-12-29 21:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_hsum`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace QAux

open Finset

private lemma inv_eq (p : ℕ) (hp : 3 ≤ p) : (1 - 2 / (p : ℝ))⁻¹ = 1 + 2 / ((p : ℝ) - 2) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 2 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  have h4 : 1 - 2 / (p : ℝ) = ((p : ℝ) - 2) / p := by field_simp
  rw [h4, inv_div]
  field_simp
  ring

/-- telescoping bound `∑_{3 ≤ n ≤ M} 2/(n(n-2)) ≤ 2 - 2/(M-1)`. -/
private lemma tele (M : ℕ) (hM : 2 ≤ M) :
    ∑ n ∈ Finset.Icc 3 M, 2 / ((n : ℝ) * ((n : ℝ) - 2)) ≤ 2 - 2 / ((M : ℝ) - 1) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    push_cast
    have h1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
    have h2 : (2 : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 1 - 2)) ≤ 2 / ((M : ℝ) - 1) - 2 / (M : ℝ) := by
      have : (2 : ℝ) / ((M : ℝ) - 1) - 2 / (M : ℝ) = 2 / ((M : ℝ) * ((M : ℝ) - 1)) := by
        field_simp; ring
      rw [this]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have : (M : ℝ) + 1 - 1 = M := by ring
    rw [this]
    linarith

end QAux

open QAux Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246q_hsum : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
    ∑ m ∈ Finset.Icc 1 M, (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / m ≤
      C * (1 + Real.log M) := by
  refine ⟨Real.exp 2, Real.exp_pos _, fun M hM => ?_⟩
  classical
  set Pr : Finset ℕ := (Finset.Icc 3 M).filter Nat.Prime with hPr
  set g : ℕ → ℝ := fun p => 2 / ((p : ℝ) - 2) with hg
  set F : ℕ → Finset ℕ := fun m => m.primeFactors.filter (fun p => 2 < p) with hF
  have hFPr : ∀ m ∈ Finset.Icc 1 M, F m ⊆ Pr := by
    intro m hm p hp
    simp only [hF, Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpm, hm0⟩, h2⟩ := hp
    simp only [hPr, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, hpp⟩
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm).trans (Finset.mem_Icc.mp hm).2
  -- expand the product
  have hexp : ∀ m ∈ Finset.Icc 1 M, (∏ p ∈ F m, (1 - 2 / (p : ℝ))⁻¹) =
      ∑ t ∈ Pr.powerset, if t ⊆ F m then ∏ p ∈ t, g p else 0 := by
    intro m hm
    have h1 : (∏ p ∈ F m, (1 - 2 / (p : ℝ))⁻¹) = ∏ p ∈ F m, (1 + g p) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp only [hF, Finset.mem_filter] at hp
      exact inv_eq p hp.2
    rw [h1, Finset.prod_one_add, ← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro ht; exact ⟨ht.trans (hFPr m hm), ht⟩
    · intro ht; exact ht.2
  -- exchange the sums
  have hswap : ∑ m ∈ Finset.Icc 1 M, (∏ p ∈ F m, (1 - 2 / (p : ℝ))⁻¹) / m =
      ∑ t ∈ Pr.powerset, (∏ p ∈ t, g p) * ∑ m ∈ Finset.Icc 1 M, (if t ⊆ F m then (1 : ℝ) / m else 0) := by
    rw [Finset.sum_congr rfl (fun m hm => by rw [hexp m hm, Finset.sum_div])]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp [div_eq_mul_inv]
  -- the inner sum
  have hinner : ∀ t ∈ Pr.powerset,
      ∑ m ∈ Finset.Icc 1 M, (if t ⊆ F m then (1 : ℝ) / m else 0) ≤
        (1 + Real.log M) / ∏ p ∈ t, (p : ℝ) := by
    intro t ht
    have htPr : t ⊆ Pr := Finset.mem_powerset.mp ht
    have htp : ∀ p ∈ t, p.Prime := fun p hp => (Finset.mem_filter.mp (htPr hp)).2
    set d : ℕ := ∏ p ∈ t, p with hd
    have hd1 : 1 ≤ d := Finset.prod_pos (fun p hp => (htp p hp).pos)
    have hdR : ((d : ℕ) : ℝ) = ∏ p ∈ t, (p : ℝ) := by rw [hd]; push_cast; rfl
    rw [← hdR]
    have h1 : ∑ m ∈ Finset.Icc 1 M, (if t ⊆ F m then (1 : ℝ) / m else 0) ≤
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ m), (1 : ℝ) / m := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro m hm
      split_ifs with h h'
      · exact le_rfl
      · exfalso; apply h'
        have : ∀ p ∈ t, p ∣ m := by
          intro p hp
          have := h hp
          simp only [hF, Finset.mem_filter, Nat.mem_primeFactors] at this
          exact this.1.2.1
        exact Finset.prod_primes_dvd m (fun p hp => (htp p hp).prime) this
      · positivity
      · exact le_rfl
    have h2 : ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ m), (1 : ℝ) / m ≤
        ∑ m ∈ (Finset.Icc 1 M).image (fun k => d * k), (1 : ℝ) / m := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨hm1, hmM⟩, k, rfl⟩ := hm
        simp only [Finset.mem_image, Finset.mem_Icc]
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with h0 | h0
          · subst h0; omega
          · exact h0
        · calc k ≤ d * k := Nat.le_mul_of_pos_left k hd1
            _ ≤ M := hmM
      · intro m _ _; positivity
    have h3 : ∑ m ∈ (Finset.Icc 1 M).image (fun k => d * k), (1 : ℝ) / m =
        ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) * k) := by
      rw [Finset.sum_image]
      · push_cast; rfl
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hd1 hab
    have h4 : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) * k) =
        (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [one_div_mul_one_div]
    have h5 : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / k ≤ 1 + Real.log M := by
      have := harmonic_le_one_add_log M
      rw [harmonic_eq_sum_Icc] at this
      simpa [one_div] using this
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ = _ := h4
      _ ≤ (1 / (d : ℝ)) * (1 + Real.log M) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by rw [one_div_mul_eq_div]
  -- combine
  have hgnn : ∀ p ∈ Pr, 0 ≤ g p := by
    intro p hp
    simp only [hPr, Finset.mem_filter, Finset.mem_Icc] at hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
    simp only [hg]
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  have hg0 : ∀ p ∈ Pr, 0 ≤ g p / p := by
    intro p hp
    have := hgnn p hp
    positivity
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hprod : ∑ t ∈ Pr.powerset, (∏ p ∈ t, g p) / ∏ p ∈ t, (p : ℝ) = ∏ p ∈ Pr, (1 + g p / p) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro t _
    exact (Finset.prod_div_distrib _ _).symm
  have hexp2 : ∏ p ∈ Pr, (1 + g p / p) ≤ Real.exp 2 := by
    calc ∏ p ∈ Pr, (1 + g p / p) ≤ ∏ p ∈ Pr, Real.exp (g p / p) :=
          Finset.prod_le_prod (fun p hp => by linarith [hg0 p hp])
            (fun p hp => by linarith [Real.add_one_le_exp (g p / p)])
      _ = Real.exp (∑ p ∈ Pr, g p / p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          have hsub : ∑ p ∈ Pr, g p / p ≤ ∑ n ∈ Finset.Icc 3 M, 2 / ((n : ℝ) * ((n : ℝ) - 2)) := by
            calc ∑ p ∈ Pr, g p / p = ∑ p ∈ Pr, 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
                  apply Finset.sum_congr rfl
                  intro p hp
                  simp only [hg]
                  rw [div_div, mul_comm]
              _ ≤ _ := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · exact Finset.filter_subset _ _
                  · intro n hn _
                    simp only [Finset.mem_Icc] at hn
                    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn.1
                    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
                    positivity
          by_cases hM2 : 2 ≤ M
          · have := tele M hM2
            have h1 : (0 : ℝ) ≤ 2 / ((M : ℝ) - 1) := by
              have : (1 : ℝ) < M := by exact_mod_cast hM2
              apply div_nonneg (by norm_num); linarith
            linarith
          · have : M = 1 := by omega
            subst this
            simpa using hsub.trans (by simp)
  calc ∑ m ∈ Finset.Icc 1 M, (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹) / m
      = ∑ t ∈ Pr.powerset, (∏ p ∈ t, g p) * ∑ m ∈ Finset.Icc 1 M, (if t ⊆ F m then (1 : ℝ) / m else 0) := hswap
    _ ≤ ∑ t ∈ Pr.powerset, (∏ p ∈ t, g p) * ((1 + Real.log M) / ∏ p ∈ t, (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro t ht
        apply mul_le_mul_of_nonneg_left (hinner t ht)
        apply Finset.prod_nonneg
        intro p hp
        have htPr : t ⊆ Pr := Finset.mem_powerset.mp ht
        exact hgnn p (htPr hp)
    _ = (1 + Real.log M) * ∑ t ∈ Pr.powerset, (∏ p ∈ t, g p) / ∏ p ∈ t, (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ = (1 + Real.log M) * ∏ p ∈ Pr, (1 + g p / p) := by rw [hprod]
    _ ≤ (1 + Real.log M) * Real.exp 2 := mul_le_mul_of_nonneg_left hexp2 (by linarith)
    _ = _ := by ring
