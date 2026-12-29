/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244i_divisor_sum`, Prove2Me theorem 8e1a29d1-0378-56a2-97b0-fe00371572c5
  https://prove2.me/theorems/8e1a29d1-0378-56a2-97b0-fe00371572c5
Submission 099b7970-3982-464a-878a-a4dd81badd21 by vincentmele,
  submitted 2026-12-27 13:20 UTC, accepted 2026-12-27 13:21 UTC.
Statement by vincentmele, published 2026-12-27 12:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:21 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244i_divisor_sum`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

open Finset

namespace P244I

/-- `∑_{n ≤ N} n^{-σ} ≤ N^{1-σ}/(1-σ)` for `0 < σ < 1`. -/
private lemma harm_rpow (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) / (1 - σ) := by
  have ha : 0 < 1 - σ := by linarith
  induction N with
  | zero => simp [Real.zero_rpow ha.ne']
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have e : 1 + -1 / ((N : ℝ) + 1) = (N : ℝ) / ((N : ℝ) + 1) := by field_simp; ring
    have h1 := rpow_one_add_le_one_add_mul_self (s := -1 / ((N : ℝ) + 1))
      (by rw [le_div_iff₀ hN1]; linarith) ha.le (by linarith)
    rw [e, Real.div_rpow (Nat.cast_nonneg N) hN1.le, div_le_iff₀ (Real.rpow_pos_of_pos hN1 _)] at h1
    have h3 : ((N : ℝ) + 1) ^ (1 - σ) * ((1 - σ) * (-1 / ((N : ℝ) + 1))) =
        -((1 - σ) * ((N : ℝ) + 1) ^ (-σ)) := by
      rw [show (-σ) = (1 - σ) - 1 by ring, Real.rpow_sub_one hN1.ne']; field_simp
    have h4 : (N : ℝ) ^ (1 - σ) ≤ ((N : ℝ) + 1) ^ (1 - σ) - (1 - σ) * ((N : ℝ) + 1) ^ (-σ) := by
      have h5 : (1 - σ) * (-1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) ^ (1 - σ) =
          -((1 - σ) * ((N : ℝ) + 1) ^ (-σ)) := by rw [mul_comm]; exact h3
      linarith
    rw [le_div_iff₀ ha] at ih ⊢
    push_cast
    nlinarith [ih, h4]

/-- The arithmetic function `n ↦ n^{-σ}` (zero at `0`). -/
private noncomputable def fσ (σ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n : ℝ) ^ (-σ), by simp⟩

private lemma fσ_mult (σ : ℝ) : (fσ σ).IsMultiplicative := by
  refine ⟨by simp [fσ], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [fσ, hm]
  by_cases hn : n = 0
  · simp [fσ, hn]
  simp only [fσ, ArithmeticFunction.coe_mk, hm, hn, Nat.mul_eq_zero, or_self, if_false]
  push_cast
  exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

private lemma geom_prime_pow (σ : ℝ) (hσ0 : 0 < σ) (p k : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ k).divisors, fσ σ d ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  rw [Nat.sum_divisors_prime_pow hp]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
  have hr1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hterm : ∀ i ∈ Finset.range (k + 1), fσ σ (p ^ i) = ((p : ℝ) ^ (-σ)) ^ i := by
    intro i _
    simp only [fσ, ArithmeticFunction.coe_mk, if_neg (pow_ne_zero i hp.ne_zero)]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      ← Real.rpow_mul (by linarith), mul_comm]
  rw [Finset.sum_congr rfl hterm]
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1) hr0 hr1
  rw [Finset.range_eq_Ico]
  refine this.trans (le_of_eq ?_)
  rw [pow_zero, one_div]

private lemma divisor_sum_le_euler (σ : ℝ) (hσ0 : 0 < σ) (L : ℕ) (hL : L ≠ 0) :
    ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) ≤ ∏ p ∈ L.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have hmul : ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * fσ σ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul (fσ_mult σ)
  have hsum : ∀ n : ℕ, ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * fσ σ) n =
      ∑ d ∈ n.divisors, fσ σ d := fun n => ArithmeticFunction.coe_zeta_mul_apply
  have h1 : ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) = ∑ d ∈ L.divisors, fσ σ d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    simp [fσ, (Nat.pos_of_mem_divisors hd).ne']
  rw [h1, ← hsum, hmul.multiplicative_factorization _ hL, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · rw [hsum]; exact Finset.sum_nonneg fun d _ => by
      simp only [fσ, ArithmeticFunction.coe_mk]; split_ifs <;> positivity
  · rw [hsum]
    exact geom_prime_pow σ hσ0 p _ (Nat.prime_of_mem_primeFactors hp)

private lemma inv_one_sub_le_exp (u q : ℝ) (hu : 0 ≤ u) (huq : u ≤ q) (hq : q < 1) :
    (1 - u)⁻¹ ≤ Real.exp ((1 - q)⁻¹ * u) := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - u := by linarith
  have h3 : (1 - u)⁻¹ = 1 + u / (1 - u) := by field_simp; ring
  have h4 : u / (1 - u) ≤ (1 - q)⁻¹ * u := by
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left hu h1 (by linarith)
  calc (1 - u)⁻¹ = 1 + u / (1 - u) := h3
    _ ≤ 1 + (1 - q)⁻¹ * u := by linarith
    _ ≤ Real.exp ((1 - q)⁻¹ * u) := by linarith [Real.add_one_le_exp ((1 - q)⁻¹ * u)]


/-- The sum of `ℓ^{-σ}` over a set of primes whose product is at most `L`. -/
private lemma prime_rpow_sum (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (L : ℕ) (hL : 1 ≤ L) (hPL : ∏ p ∈ P, p ≤ L) :
    ∑ p ∈ P, (p : ℝ) ^ (-σ) ≤ 4 * Real.log L ^ (1 - σ) / (1 - σ) := by
  have ha : 0 < 1 - σ := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hR : 0 ≤ 4 * Real.log L ^ (1 - σ) / (1 - σ) := by positivity
  set s := P.card with hs
  have h2s : 2 ^ s ≤ ∏ p ∈ P, p := Finset.pow_card_le_prod _ _ _ (fun p hp => (hP p hp).two_le)
  have hsL : (s : ℝ) ≤ 2 * Real.log L := by
    have h1 : ((2 : ℝ) ^ s) ≤ L := by exact_mod_cast h2s.trans hPL
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · have : P = ∅ := Finset.card_eq_zero.1 h0
    simp [this]; exact hR
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hpos
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ s)]
  have hP1 : ∑ p ∈ P.filter (fun p => p ≤ s), (p : ℝ) ^ (-σ) ≤ (s : ℝ) ^ (1 - σ) / (1 - σ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (harm_rpow σ hσ0 hσ1 s)
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_Icc.2 ⟨(hP p hp.1).one_lt.le, hp.2⟩
  have hP2 : ∑ p ∈ P.filter (fun p => ¬ p ≤ s), (p : ℝ) ^ (-σ) ≤ (s : ℝ) ^ (1 - σ) := by
    have hterm : ∀ p ∈ P.filter (fun p => ¬ p ≤ s), (p : ℝ) ^ (-σ) ≤ (s : ℝ) ^ (-σ) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have : (s : ℝ) ≤ p := by exact_mod_cast (not_le.1 hp.2).le
      exact Real.rpow_le_rpow_of_nonpos (by linarith) this (by linarith)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have hc : ((P.filter (fun p => ¬ p ≤ s)).card : ℝ) ≤ s := by
      exact_mod_cast Finset.card_filter_le _ _
    calc ((P.filter (fun p => ¬ p ≤ s)).card : ℝ) * (s : ℝ) ^ (-σ) ≤ s * (s : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (s : ℝ) ^ (1 - σ) := by
          rw [show (1 - σ) = 1 + (-σ) by ring, Real.rpow_add (by linarith), Real.rpow_one]
  have hsa : (s : ℝ) ^ (1 - σ) ≤ 2 * Real.log L ^ (1 - σ) := by
    calc (s : ℝ) ^ (1 - σ) ≤ (2 * Real.log L) ^ (1 - σ) := Real.rpow_le_rpow (by positivity) hsL ha.le
      _ = 2 ^ (1 - σ) * Real.log L ^ (1 - σ) := Real.mul_rpow (by norm_num) hlogL
      _ ≤ 2 * Real.log L ^ (1 - σ) := by
          have : (2 : ℝ) ^ (1 - σ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 - σ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hsa' : (s : ℝ) ^ (1 - σ) ≤ (s : ℝ) ^ (1 - σ) / (1 - σ) := by
    rw [le_div_iff₀ ha]
    have : 0 ≤ (s : ℝ) ^ (1 - σ) := by positivity
    nlinarith
  calc _ ≤ (s : ℝ) ^ (1 - σ) / (1 - σ) + (s : ℝ) ^ (1 - σ) / (1 - σ) := by linarith
    _ = 2 * (s : ℝ) ^ (1 - σ) / (1 - σ) := by ring
    _ ≤ 2 * (2 * Real.log L ^ (1 - σ)) / (1 - σ) := by gcongr
    _ = 4 * Real.log L ^ (1 - σ) / (1 - σ) := by ring

end P244I

open P244I in
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244i_divisor_sum : ∃ c : ℝ → ℝ, (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < c σ) ∧
    (∀ K : Set ℝ, K ⊆ Set.Ioo 0 1 → IsCompact K → BddAbove (c '' K)) ∧
    ∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ L : ℕ, 1 ≤ L →
      ∑ d ∈ L.divisors, (d : ℝ) ^ (-σ) ≤ Real.exp (c σ * Real.log L ^ (1 - σ)) := by
  have hq : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, (2 : ℝ) ^ (-σ) < 1 := fun σ hσ =>
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hσ.1])
  refine ⟨fun σ => 4 / ((1 - (2 : ℝ) ^ (-σ)) * (1 - σ)), ?_, ?_, ?_⟩
  · intro σ hσ
    have := hq σ hσ
    have h2 : 0 < 1 - σ := by linarith [hσ.2]
    have h3 : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
    positivity
  · intro K hK hKc
    refine hKc.bddAbove_image ?_
    have hcont : ContinuousOn (fun σ : ℝ => 4 / ((1 - (2 : ℝ) ^ (-σ)) * (1 - σ))) (Set.Ioo 0 1) := by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · have : Continuous fun σ : ℝ => (2 : ℝ) ^ (-σ) :=
          (Real.continuous_const_rpow (by norm_num)).comp continuous_neg
        exact (continuousOn_const.sub this.continuousOn).mul (continuousOn_const.sub continuousOn_id)
      · intro σ hσ
        have := hq σ hσ
        have h2 : 0 < 1 - σ := by linarith [hσ.2]
        have h3 : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
        positivity
    exact hcont.mono hK
  · intro σ hσ L hL
    obtain ⟨hσ0, hσ1⟩ := hσ
    have hL0 : L ≠ 0 := by omega
    have hq1 := hq σ ⟨hσ0, hσ1⟩
    refine (divisor_sum_le_euler σ hσ0 L hL0).trans ?_
    have hterm : ∀ p ∈ L.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
        Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * (p : ℝ) ^ (-σ)) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact inv_one_sub_le_exp _ _ (by positivity)
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)) hq1
    refine (Finset.prod_le_prod (fun p _ => ?_) hterm).trans ?_
    · have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors ‹p ∈ L.primeFactors›).two_le
      have := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith : -σ ≤ 0)
      exact inv_nonneg.2 (by linarith)
    rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
    have hP := prime_rpow_sum σ hσ0 hσ1 L.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) L hL
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd L))
    have hc : 0 < (1 - (2 : ℝ) ^ (-σ))⁻¹ := inv_pos.2 (by linarith)
    calc (1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ p ∈ L.primeFactors, (p : ℝ) ^ (-σ)
        ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ * (4 * Real.log L ^ (1 - σ) / (1 - σ)) :=
          mul_le_mul_of_nonneg_left hP hc.le
      _ = 4 / ((1 - (2 : ℝ) ^ (-σ)) * (1 - σ)) * Real.log L ^ (1 - σ) := by
          field_simp
