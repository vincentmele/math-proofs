/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244j_smooth_recursion`, Prove2Me theorem 9de5bca5-8ec5-583a-894f-bd719d2e8152
  https://prove2.me/theorems/9de5bca5-8ec5-583a-894f-bd719d2e8152
Submission e79ec45b-6618-465a-98bb-12ad596ea427 by vincentmele,
  submitted 2026-12-27 13:28 UTC, accepted 2026-12-27 13:30 UTC.
Statement by vincentmele, published 2026-12-27 13:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244j_smooth_recursion`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

open Real Finset

/-- For a `y`-smooth `n ≤ t < 2^(K+1)`, `log n = ∑_{p ≤ y} ∑_{1 ≤ k ≤ K} [p^k ∣ n] log p`. -/
private lemma p244jsr_log_eq (y t : ℝ) (K : ℕ) (hK : t < 2 ^ (K + 1)) (n : ℕ)
    (hn : n ∈ (Finset.Icc 1 ⌊t⌋₊).filter fun n => ∀ p : ℕ, p ∈ n.primeFactors → (p : ℝ) ≤ y) :
    Real.log n = ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime,
      ∑ k ∈ Finset.Icc 1 K, (if p ^ k ∣ n then Real.log p else 0) := by
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨⟨hn1, hnt⟩, hsm⟩ := hn
  have hn0 : n ≠ 0 := by omega
  have ht0 : 0 ≤ t := by
    rcases le_or_gt 0 t with h | h
    · exact h
    · rw [Nat.floor_of_nonpos h.le] at hnt; omega
  have hnt' : (n : ℝ) ≤ t := (Nat.le_floor_iff ht0).1 hnt
  have hsub : n.primeFactors ⊆ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpy := hsm p hp
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg _) hpy
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hpr.pos, (Nat.le_floor_iff hy0).2 hpy⟩, hpr⟩
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.1 hp).2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfK : n.factorization p ≤ K := by
      have h1 : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      have h2 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) h1
      have h3 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
        Nat.pow_le_pow_left hpr.two_le _
      have h4 : ((2 ^ n.factorization p : ℕ) : ℝ) < 2 ^ (K + 1) := by
        calc ((2 ^ n.factorization p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3.trans h2
          _ ≤ t := hnt'
          _ < 2 ^ (K + 1) := hK
      have h5 : 2 ^ n.factorization p < 2 ^ (K + 1) := by exact_mod_cast h4
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h5
      omega
    have hset : (Finset.Icc 1 K).filter (fun k => p ^ k ∣ n) = Finset.Icc 1 (n.factorization p) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, hpr.pow_dvd_iff_le_factorization hn0]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hfK⟩, h2⟩
    rw [hset, Nat.card_Icc]
    simp
  · intro p hp hpn
    have hpr : p.Prime := (Finset.mem_filter.1 hp).2
    have : n.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      right; left
      intro hd
      exact hpn (Nat.mem_primeFactors.2 ⟨hpr, hd, hn0⟩)
    rw [this]; simp

/-- The number of smooth `n ≤ t` divisible by `p^k` is at most `Ψ(t/p^k, y)`. -/
private lemma p244jsr_card_dvd (y t : ℝ) (p k : ℕ) (hp : p.Prime) :
    (((Finset.Icc 1 ⌊t⌋₊).filter fun n => ∀ q : ℕ, q ∈ n.primeFactors → (q : ℝ) ≤ y).filter
        (fun n => p ^ k ∣ n)).card ≤ PsiSmooth (t / p ^ k) y := by
  unfold PsiSmooth
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hpkR : (0 : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hpk
  apply Finset.card_le_card_of_injOn (fun n => n / p ^ k)
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnt⟩, hsm⟩, hdvd⟩ := hn
    have hn0 : n ≠ 0 := by omega
    have ht0 : 0 ≤ t := by
      rcases le_or_gt 0 t with h | h
      · exact h
      · rw [Nat.floor_of_nonpos h.le] at hnt; omega
    have hnt' : (n : ℝ) ≤ t := (Nat.le_floor_iff ht0).1 hnt
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpk
    · apply Nat.le_floor
      rw [Nat.cast_div hdvd (by exact_mod_cast hpk.ne'), Nat.cast_pow]
      exact div_le_div_of_nonneg_right hnt' hpkR.le
    · intro q hq
      exact hsm q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hn0 hq)
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have h1 := Nat.div_mul_cancel ha.2
    have h2 := Nat.div_mul_cancel hb.2
    simp only at hab
    rw [← h1, ← h2, hab]

private lemma p244jsr_main (y t : ℝ) (K : ℕ) (hy : 2 ≤ y) (hyt : y ≤ t) (hK : t < 2 ^ (K + 1)) :
    (PsiSmooth t y : ℝ) * Real.log (t / y) ≤
      ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 K,
          Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) +
        (PsiSmooth (t / y) y : ℝ) * Real.log t := by
  set S := (Finset.Icc 1 ⌊t⌋₊).filter fun n => ∀ q : ℕ, q ∈ n.primeFactors → (q : ℝ) ≤ y with hS
  set P := (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime with hP
  have hy0 : 0 < y := by linarith
  have ht0 : 0 < t := by linarith
  have hlty : 0 ≤ Real.log (t / y) := Real.log_nonneg (by rw [le_div_iff₀ hy0]; linarith)
  have hlogt : Real.log (t / y) ≤ Real.log t := by
    rw [Real.log_div ht0.ne' hy0.ne']; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ y)]
  have hΨ : (PsiSmooth t y : ℝ) = (S.card : ℝ) := by rw [hS]; rfl
  -- step 1: Ψ(t) log(t/y) ≤ ∑ log n + Ψ(t/y) log(t/y)
  have hstep1 : (S.card : ℝ) * Real.log (t / y) ≤
      ∑ n ∈ S, Real.log n + (PsiSmooth (t / y) y : ℝ) * Real.log (t / y) := by
    have hpt : ∀ n ∈ S, Real.log (t / y) ≤
        Real.log n + (if (n : ℝ) ≤ t / y then Real.log (t / y) else 0) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      split_ifs with h
      · linarith [Real.log_nonneg hn1']
      · push Not at h
        have := Real.log_le_log (by positivity) h.le
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : (S.filter fun n : ℕ => (n : ℝ) ≤ t / y).card ≤ PsiSmooth (t / y) y := by
      unfold PsiSmooth
      apply Finset.card_le_card
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      obtain ⟨hnS, hnty⟩ := hn
      rw [hS, Finset.mem_filter, Finset.mem_Icc] at hnS
      refine ⟨Finset.mem_Icc.2 ⟨hnS.1.1, Nat.le_floor hnty⟩, hnS.2⟩
    have hcard' : ((S.filter fun n : ℕ => (n : ℝ) ≤ t / y).card : ℝ) ≤ PsiSmooth (t / y) y := by
      exact_mod_cast hcard
    nlinarith
  -- step 2: ∑ log n ≤ ∑_p ∑_k log p Ψ(t/p^k)
  have hstep2 : ∑ n ∈ S, Real.log n ≤
      ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K, Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) := by
    calc ∑ n ∈ S, Real.log n
        = ∑ n ∈ S, ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K, (if p ^ k ∣ n then Real.log p else 0) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact p244jsr_log_eq y t K hK n hn
      _ = ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K, ∑ n ∈ S, (if p ^ k ∣ n then Real.log p else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
      _ ≤ ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 K, Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpr : p.Prime := (Finset.mem_filter.1 hp).2
          have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          apply Finset.sum_le_sum
          intro k _
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
          apply mul_le_mul_of_nonneg_left _ hlp
          exact_mod_cast p244jsr_card_dvd y t p k hpr
  rw [hΨ]
  have h3 : (PsiSmooth (t / y) y : ℝ) * Real.log (t / y) ≤ (PsiSmooth (t / y) y : ℝ) * Real.log t :=
    mul_le_mul_of_nonneg_left hlogt (Nat.cast_nonneg _)
  linarith

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244j_smooth_recursion (y t : ℝ) (K : ℕ) (hy : 2 ≤ y) (hyt : y ≤ t) (hK : t < 2 ^ (K + 1)) :
    (PsiSmooth t y : ℝ) * Real.log (t / y) ≤
      ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime, ∑ k ∈ Finset.Icc 1 K,
          Real.log p * (PsiSmooth (t / p ^ k) y : ℝ) +
        (PsiSmooth (t / y) y : ℝ) * Real.log t :=
  p244jsr_main y t K hy hyt hK
