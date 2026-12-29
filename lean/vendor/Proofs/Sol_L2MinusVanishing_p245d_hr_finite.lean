/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245d_hr_finite`, Prove2Me theorem 3fa9c2bf-9654-5cd9-84b6-f580df9137c0
  https://prove2.me/theorems/3fa9c2bf-9654-5cd9-84b6-f580df9137c0
Submission 0e99b431-9b62-4dfb-b253-1e0ae1cbf8fc by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:57 UTC.
Statement by vincentmele, published 2026-12-27 01:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245d_hr_finite`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245DHF

/-- A power of two near `n`, so that `n / 2 ^ kk n` lies in `[0.7, 1.42]`. -/
private def kk (n : ℕ) : ℕ := Nat.log 2 (n * 1000 / 1414) + 1

/-- Rational upper bound for `log n`: `log n = k log 2 + log (n / 2^k) ≤ k log 2 + (n / 2^k - 1)`. -/
private def ubq (n : ℕ) : ℚ := (kk n : ℚ) * (6931471808 / 10 ^ 10) + ((n : ℚ) / 2 ^ kk n - 1)

/-- Rational lower bound for `log n`: `log y ≥ 1 - 1 / y`. -/
private def lbq (n : ℕ) : ℚ := (kk n : ℚ) * (6931471803 / 10 ^ 10) + (1 - 2 ^ kk n / (n : ℚ))

/-- Primality test, valid below `169 = 13 ^ 2`. -/
private def Qb (n : ℕ) : Bool := decide (2 ≤ n) && [2, 3, 5, 7, 11].all (fun d => n ≤ d || n % d != 0)

private lemma PL_ge : ∀ d ∈ [2, 3, 5, 7, 11], 2 ≤ d := by decide +kernel

private lemma PL_primes : ∀ d, d < 13 → d.Prime → d ∈ [2, 3, 5, 7, 11] := by decide +kernel

private lemma Qb_iff (n : ℕ) (hn2 : n < 169) : Qb n = true ↔ n.Prime := by
  by_cases hn : 2 ≤ n
  · have hQ : Qb n = true ↔ ∀ d ∈ [2, 3, 5, 7, 11], d < n → n % d ≠ 0 := by
      simp only [Qb, hn, decide_true, Bool.true_and, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, bne_iff_ne, ne_eq]
      constructor
      · intro h d hd hlt
        rcases h d hd with h | h
        · omega
        · exact h
      · intro h d hd
        by_cases h3 : n ≤ d
        · exact Or.inl h3
        · exact Or.inr (h d hd (by omega))
    rw [hQ]
    constructor
    · intro h
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have hd : n.minFac < 13 := by nlinarith
      have hdp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hdn : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).1 hnp
      exact h _ (PL_primes _ hd hdp) hdn (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
    · intro hp d hd hlt hmod
      have h2 := PL_ge d hd
      have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
      omega
  · have : Qb n = false := by simp [Qb, hn]
    rw [this]
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd h.two_le hn

set_option maxRecDepth 100000 in
private lemma fin_check : ∀ p ∈ Finset.range 128, ∀ q ∈ Finset.range 128,
    (2 ≤ p ∧ Qb p = true ∧ Qb q = true ∧ p ≤ q) →
      ∑ r ∈ (Finset.Icc p q).filter (fun r => Qb r = true), ubq r / (r : ℚ) + ubq p - lbq q ≤ 3 / 5 := by
  decide +kernel

private lemma log_ub (n : ℕ) (hn : 1 ≤ n) : Real.log n ≤ ((ubq n : ℚ) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_two_lt_d9
  set k := kk n with hk
  have hy : (0 : ℝ) < (n : ℝ) / 2 ^ k := by positivity
  have h1 := Real.log_le_sub_one_of_pos hy
  have h3 : Real.log n = k * Real.log 2 + Real.log ((n : ℝ) / 2 ^ k) := by
    rw [Real.log_div hn'.ne' (by positivity), Real.log_pow]; ring
  simp only [ubq, ← hk]
  push_cast
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

private lemma log_lb (n : ℕ) (hn : 1 ≤ n) : ((lbq n : ℚ) : ℝ) ≤ Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_two_gt_d9
  set k := kk n with hk
  have hy : (0 : ℝ) < (n : ℝ) / 2 ^ k := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hy
  have h3 : Real.log n = k * Real.log 2 + Real.log ((n : ℝ) / 2 ^ k) := by
    rw [Real.log_div hn'.ne' (by positivity), Real.log_pow]; ring
  have h4 : ((n : ℝ) / 2 ^ k)⁻¹ = 2 ^ k / n := by rw [inv_div]
  simp only [lbq, ← hk]
  push_cast
  rw [h4] at h1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

end P245DHF

open P245DHF in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245d_hr_finite (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < 128) :
    ∑ p ∈ (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p), Real.log p / p ≤
      Real.log b - Real.log a + 3 / 5 := by
  classical
  set S := (Finset.Icc 1 b).filter (fun p : ℕ => p.Prime ∧ a ≤ p) with hS
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hlogab : Real.log a ≤ Real.log b :=
    Real.log_le_log ha0 (by exact_mod_cast hab)
  by_cases hne : S.Nonempty
  · set p := S.min' hne with hp
    set q := S.max' hne with hq
    have hpS : p ∈ S := Finset.min'_mem S hne
    have hqS : q ∈ S := Finset.max'_mem S hne
    have hpq : p ≤ q := Finset.min'_le S q hqS
    have hpS' := Finset.mem_filter.1 hpS
    have hqS' := Finset.mem_filter.1 hqS
    have hp1 := Finset.mem_Icc.1 hpS'.1
    have hq1 := Finset.mem_Icc.1 hqS'.1
    have hSeq : S = (Finset.Icc p q).filter (fun r => Nat.Prime r) := by
      ext r
      simp only [hS, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hr, har⟩
        have hr' : r ∈ S := by simp only [hS, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h1, h2⟩, hr, har⟩
        exact ⟨⟨Finset.min'_le S r hr', Finset.le_max' S r hr'⟩, hr⟩
      · rintro ⟨⟨h1, h2⟩, hr⟩
        exact ⟨⟨hr.one_lt.le, by omega⟩, hr, by omega⟩
    have hfq : (Finset.Icc p q).filter (fun r => Nat.Prime r) =
        (Finset.Icc p q).filter (fun r => Qb r = true) := by
      apply Finset.filter_congr
      intro r hr
      have := Finset.mem_Icc.1 hr
      exact (Qb_iff r (by omega)).symm
    have hchk := fin_check p (Finset.mem_range.2 (by omega)) q (Finset.mem_range.2 (by omega))
      ⟨hpS'.2.1.two_le, (Qb_iff p (by omega)).2 hpS'.2.1, (Qb_iff q (by omega)).2 hqS'.2.1, hpq⟩
    have hchkR : (∑ r ∈ (Finset.Icc p q).filter (fun r => Qb r = true), ((ubq r : ℚ) : ℝ) / (r : ℝ))
        + (ubq p : ℝ) - (lbq q : ℝ) ≤ 3 / 5 := by
      have := (Rat.cast_le (K := ℝ)).2 hchk
      push_cast at this
      exact this
    have hsum : ∑ r ∈ S, Real.log r / r ≤
        ∑ r ∈ (Finset.Icc p q).filter (fun r => Qb r = true), ((ubq r : ℚ) : ℝ) / (r : ℝ) := by
      rw [hSeq, hfq]
      apply Finset.sum_le_sum
      intro r hr
      have := Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1
      exact div_le_div_of_nonneg_right (log_ub r (by omega)) (Nat.cast_nonneg r)
    have h1 := log_ub p (by omega)
    have h2 := log_lb q (by omega)
    have h3 : Real.log a ≤ Real.log p :=
      Real.log_le_log ha0 (by exact_mod_cast hpS'.2.2)
    have h4 : Real.log q ≤ Real.log b :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast hq1.2)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp only [Finset.sum_empty]; linarith
