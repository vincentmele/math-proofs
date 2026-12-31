/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_sing`, Prove2Me theorem fdc5ed3f-c71a-5d65-8c77-c8d7cfa93932
  https://prove2.me/theorems/fdc5ed3f-c71a-5d65-8c77-c8d7cfa93932
Submission 6f2a69e6-a055-4b61-bc6b-169f5abe7c9e by vincentmele,
  submitted 2026-12-30 02:26 UTC, accepted 2026-12-30 02:27 UTC.
Statement by vincentmele, published 2026-12-30 02:13 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:27 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_sing`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_ArtinPrimitiveRoots_mertens_product

/-!
# The singular series of a pair of linear forms is `O(log log n)`

`f(p) = 1 + 1/(p − 2) ≤ (1 − 1/p)⁻¹ (1 + 3/p²)` for `p ≥ 3`. Split the odd primes `p ∣ n` at `Y = log n`: the large
ones number at most `log n / log 2` and each has `f(p) ≤ 1 + 2/Y`, so they contribute at most `e^{2/log 2} ≤ e³`;
the small ones contribute at most `e³ ∏_{p ≤ Y} (1 − 1/p)⁻¹ ≤ 2 e³ e^γ log Y` by Mertens' product theorem.
-/

namespace P246uSing

open Finset

private lemma f_le (p : ℝ) (hp : 3 ≤ p) : 1 + 1 / (p - 2) ≤ (1 - 1 / p)⁻¹ * (1 + 3 / p ^ 2) := by
  have h1 : 0 < p - 2 := by linarith
  have h2 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have e1 : (1 - 1 / p)⁻¹ = p / (p - 1) := by field_simp
  rw [e1]
  rw [show 1 + 1 / (p - 2) = (p - 1) / (p - 2) by field_simp; ring]
  rw [div_le_iff₀ h1]
  rw [show p / (p - 1) * (1 + 3 / p ^ 2) * (p - 2) = (p ^ 2 + 3) * (p - 2) / (p * (p - 1)) by
    field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma one_le_f (p : ℕ) (hp : 2 < p) : 1 ≤ 1 + 1 / ((p : ℝ) - 2) := by
  have : (2 : ℝ) < p := by exact_mod_cast hp
  have : 0 < 1 / ((p : ℝ) - 2) := by apply div_pos one_pos; linarith
  linarith

private lemma card_primeFactors_le (n : ℕ) (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have hdvd : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have hle : (∏ p ∈ n.primeFactors, p : ℕ) ≤ n := Nat.le_of_dvd (by omega) hdvd
  have h2 : (2 : ℝ) ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by norm_num)
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h3 : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ n := by
    have : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
    rwa [Nat.cast_prod] at this
  have := Real.log_le_log (by positivity) (h2.trans h3)
  rwa [Real.log_pow] at this

/-- `∏_{p ≤ Y} (1 + 3/p²) ≤ e³`. -/
private lemma prod_sq_le (Y : ℕ) :
    ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, (1 + 3 / (p : ℝ) ^ 2) ≤ Real.exp 3 := by
  have h1 : ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, (1 + 3 / (p : ℝ) ^ 2) ≤
      ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, Real.exp (3 / (p : ℝ) ^ 2) := by
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p _; have := Real.add_one_le_exp (3 / (p : ℝ) ^ 2); linarith
  rw [← Real.exp_sum] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have h2 : ∑ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, 3 / (p : ℝ) ^ 2 ≤
      ∑ i ∈ Finset.Ioo 1 (Y + 1), 3 / (i : ℝ) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Ioo]; exact ⟨hp.2.one_lt, hp.1⟩
    · intro i _ _; positivity
  have h3 : ∑ i ∈ Finset.Ioo 1 (Y + 1), 3 / (i : ℝ) ^ 2 ≤ 3 := by
    rw [Finset.sum_congr rfl (fun (i : ℕ) _ => div_eq_mul_inv (3 : ℝ) ((i : ℝ) ^ 2)), ← Finset.mul_sum]
    have := sum_Ioo_inv_sq_le (α := ℝ) 1 (Y + 1)
    norm_num at this
    linarith
  linarith

end P246uSing

open P246uSing Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_sing :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤ C * Real.log (Real.log n) := by
  -- Mertens: `∏_{p ≤ y} (1 − 1/p) ≥ e^{−γ}/(2 log y)` for large `y`
  have hmp := ArtinPrimitiveRoots.mertens_product
  set g := Real.exp (-Real.eulerMascheroniConstant) with hg
  have hgpos : 0 < g := Real.exp_pos _
  have hev : ∀ᶠ y : ℝ in Filter.atTop,
      g / 2 < ArtinPrimitiveRoots.mertensProduct y * Real.log y :=
    hmp.eventually (lt_mem_nhds (by linarith))
  obtain ⟨y₁, hy₁⟩ := Filter.eventually_atTop.1 hev
  set Y₀ := max y₁ 4 with hY₀
  have hl3 : 0 < Real.log (Real.log 3) := Real.log_pos (by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact this)
  set C₁ := Real.exp 3 * Real.exp 3 * (2 / g) with hC₁
  set C₂ := Real.exp Y₀ / Real.log (Real.log 3) with hC₂
  refine ⟨C₁ + C₂, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : 1 < Real.log n := by
    have : Real.exp 1 < n := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [Real.lt_log_iff_exp_lt hn0]; exact this
  have hll : Real.log (Real.log 3) ≤ Real.log (Real.log n) := by
    apply Real.log_le_log (Real.log_pos (by norm_num))
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hll0 : 0 < Real.log (Real.log n) := lt_of_lt_of_le hl3 hll
  set S := n.primeFactors.filter (fun p => 2 < p) with hS
  have hf1 : ∀ p ∈ S, 1 ≤ 1 + 1 / ((p : ℝ) - 2) := fun p hp => one_le_f p (Finset.mem_filter.1 hp).2
  have hF0 : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 2)) :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (hf1 p hp)
  by_cases hsmall : Real.log n < Y₀
  · -- small `n`: the product is at most `2^{ω(n)} ≤ n < e^{Y₀}`
    have h1 : ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 2)) ≤ ∏ p ∈ S, (p : ℝ) := by
      apply Finset.prod_le_prod (fun p hp => le_trans zero_le_one (hf1 p hp))
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2
      have : 1 / ((p : ℝ) - 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h2 : ∏ p ∈ S, (p : ℝ) ≤ n := by
      have hd : ∏ p ∈ S, p ∣ n :=
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
      have : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega) hd
      rwa [Nat.cast_prod] at this
    have h3 : (n : ℝ) ≤ Real.exp Y₀ := by
      rw [← Real.exp_log hn0]; exact Real.exp_le_exp.2 hsmall.le
    have h4 : Real.exp Y₀ ≤ C₂ * Real.log (Real.log n) := by
      rw [hC₂, div_mul_eq_mul_div, le_div_iff₀ hl3]
      exact mul_le_mul_of_nonneg_left hll (Real.exp_pos _).le
    have h5 : 0 ≤ C₁ * Real.log (Real.log n) := by positivity
    nlinarith
  push Not at hsmall
  -- large `n`
  set Y := Real.log n with hYdef
  have hY4 : 4 ≤ Y := le_trans (le_max_right _ _) hsmall
  have hYy : y₁ ≤ Y := le_trans (le_max_left _ _) hsmall
  have hYpos : 0 < Y := by linarith
  set small := S.filter (fun p : ℕ => (p : ℝ) ≤ Y) with hsm
  set large := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Y) with hlg
  have hsplit : ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 2)) =
      (∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2))) * ∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2)) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p : ℕ => (p : ℝ) ≤ Y) _).symm
  -- the large primes
  have hlarge : ∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2)) ≤ Real.exp 3 := by
    have h1 : ∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2)) ≤ ∏ p ∈ large, (1 + 2 / Y) := by
      apply Finset.prod_le_prod (fun p hp => le_trans zero_le_one
        (hf1 p (Finset.mem_filter.1 hp).1))
      intro p hp
      have hpY : Y < p := not_le.1 (Finset.mem_filter.1 hp).2
      have h4p : (4 : ℝ) < p := by linarith
      have : 1 / ((p : ℝ) - 2) ≤ 2 / Y := by
        rw [div_le_div_iff₀ (by linarith) hYpos]; linarith
      linarith
    have h2 : ∏ p ∈ large, (1 + 2 / Y) ≤ Real.exp (2 / Y) ^ large.card := by
      rw [Finset.prod_const]
      exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp (2 / Y); linarith) _
    have h3 : (large.card : ℝ) ≤ Y / Real.log 2 := by
      have hc := card_primeFactors_le n (by omega)
      have hsub : large.card ≤ n.primeFactors.card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card (Finset.filter_subset _ _))
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      have : (large.card : ℝ) ≤ n.primeFactors.card := by exact_mod_cast hsub
      nlinarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
    have h4 : Real.exp (2 / Y) ^ large.card = Real.exp (2 / Y * large.card) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have h5 : 2 / Y * large.card ≤ 3 := by
      have hl2 : (2 : ℝ) / 3 < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      calc 2 / Y * large.card ≤ 2 / Y * (Y / Real.log 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 / Real.log 2 := by field_simp
        _ ≤ 3 := by rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h4
      _ ≤ Real.exp 3 := Real.exp_le_exp.2 h5
  -- the small primes
  set P := (Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime with hP
  have hsmall_sub : small ⊆ P := by
    intro p hp
    rw [hsm, Finset.mem_filter, hS, Finset.mem_filter] at hp
    rw [hP, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hp.2), Nat.prime_of_mem_primeFactors hp.1.1⟩
  have hsmallP : ∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2)) ≤
      ∏ p ∈ P.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      have := hp
      rw [hsm, Finset.mem_filter, hS, Finset.mem_filter] at this
      exact Finset.mem_filter.2 ⟨hsmall_sub hp, this.1.2⟩
    · intro p hp
      exact le_trans zero_le_one (one_le_f p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2)
    · intro p hp _; exact one_le_f p (Finset.mem_filter.1 hp).2
  have hfP : ∏ p ∈ P.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) ≤
      (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ P, (1 + 3 / (p : ℝ) ^ 2) := by
    have hone : ∀ p ∈ P, 1 ≤ (1 - 1 / (p : ℝ))⁻¹ * (1 + 3 / (p : ℝ) ^ 2) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
      have h1 : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have h2 : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        rw [one_le_inv₀ h1]; have : 0 < 1 / (p : ℝ) := by positivity
        linarith
      have h3 : 1 ≤ 1 + 3 / (p : ℝ) ^ 2 := by
        have : 0 ≤ 3 / (p : ℝ) ^ 2 := by positivity
        linarith
      nlinarith
    rw [← Finset.prod_mul_distrib]
    calc ∏ p ∈ P.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))
        ≤ ∏ p ∈ P.filter (fun p => 2 < p), ((1 - 1 / (p : ℝ))⁻¹ * (1 + 3 / (p : ℝ) ^ 2)) := by
          apply Finset.prod_le_prod
          · intro p hp; exact le_trans zero_le_one (one_le_f p (Finset.mem_filter.1 hp).2)
          · intro p hp
            exact f_le p (by exact_mod_cast (Finset.mem_filter.1 hp).2)
      _ ≤ ∏ p ∈ P, ((1 - 1 / (p : ℝ))⁻¹ * (1 + 3 / (p : ℝ) ^ 2)) := by
          apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
          · intro p hp; exact le_trans zero_le_one (hone p (Finset.mem_filter.1 hp).1)
          · intro p hp _; exact hone p hp
  have hmert : ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ ≤ 2 / g * Real.log Y := by
    have h1 := hy₁ Y hYy
    have hmp_def : ArtinPrimitiveRoots.mertensProduct Y = ∏ p ∈ P, (1 - 1 / (p : ℝ)) := rfl
    rw [hmp_def] at h1
    have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
    have hprodpos : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
      apply Finset.prod_pos; intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    rw [Finset.prod_inv_distrib, ← one_div, div_le_iff₀ hprodpos]
    calc (1 : ℝ) = 2 / g * (g / 2) := by field_simp
      _ ≤ 2 / g * ((∏ p ∈ P, (1 - 1 / (p : ℝ))) * Real.log Y) :=
          mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = 2 / g * Real.log Y * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by ring
  have hsq := prod_sq_le ⌊Y⌋₊
  have hinvnn : 0 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
    apply Finset.prod_nonneg; intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have : 0 < 1 - 1 / (p : ℝ) := by linarith
    positivity
  have hsmallfin : ∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2)) ≤ Real.exp 3 * (2 / g * Real.log Y) := by
    calc _ ≤ _ := hsmallP
      _ ≤ _ := hfP
      _ ≤ (2 / g * Real.log Y) * Real.exp 3 :=
          mul_le_mul hmert hsq (Finset.prod_nonneg fun p _ => by positivity) (by
            have := Real.log_pos (show (1:ℝ) < Y by linarith); positivity)
      _ = _ := by ring
  have hsmall_nn : 0 ≤ ∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2)) :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (hf1 p (Finset.mem_filter.1 hp).1)
  rw [hsplit]
  calc (∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2))) * ∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2))
      ≤ (Real.exp 3 * (2 / g * Real.log Y)) * Real.exp 3 :=
        mul_le_mul hsmallfin hlarge (Finset.prod_nonneg fun p hp => le_trans zero_le_one
          (hf1 p (Finset.mem_filter.1 hp).1)) (by
            have := Real.log_pos (show (1:ℝ) < Y by linarith); positivity)
    _ = C₁ * Real.log Y := by rw [hC₁]; ring
    _ ≤ (C₁ + C₂) * Real.log Y := by
        have : 0 ≤ C₂ * Real.log Y := by
          have := Real.log_pos (show (1:ℝ) < Y by linarith); positivity
        nlinarith
