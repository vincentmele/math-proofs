/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210c_few`, Prove2Me theorem cf464f8b-4b6d-52cb-8f40-0eb0a7d04ea2
  https://prove2.me/theorems/cf464f8b-4b6d-52cb-8f40-0eb0a7d04ea2
Submission 54020203-feef-4d9a-9586-e7b1406acae3 by vincentmele,
  submitted 2026-12-24 17:07 UTC, accepted 2026-12-24 17:08 UTC.
Statement by vincentmele, published 2026-12-24 17:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210c_few`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_ACarmichael_card_large_prime_divisors
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_HigherCarmichael_p210c_few (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ M : ℕ, M ≠ 0 → (M : ℝ) ≤ x ^ 5 →
      (4 : ℝ) ^ M.primeFactors.card ≤ x ^ ε := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set R : ℕ := ⌈Real.exp (10 * Real.log 4 / ε)⌉₊ with hR
  have hRge : Real.exp (10 * Real.log 4 / ε) ≤ (R : ℝ) := Nat.le_ceil _
  have hR1 : (1 : ℝ) < R := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hRge
  have hlogR : 10 * Real.log 4 / ε ≤ Real.log R := by
    have := Real.log_le_log (Real.exp_pos _) hRge
    rwa [Real.log_exp] at this
  have hlogRpos : 0 < Real.log R := Real.log_pos hR1
  refine ⟨Real.exp (2 * R * Real.log 4 / ε), fun x hx M hM hMx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : 2 * R * Real.log 4 / ε ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hlogM : Real.log M ≤ 5 * Real.log x := by
    have := Real.log_le_log hMpos hMx
    rwa [Real.log_pow] at this
  have hbig := ACarmichael.card_large_prime_divisors M hM (R : ℝ) hR1
  have hsplit := Finset.card_filter_add_card_filter_not (s := M.primeFactors) (fun p : ℕ => (R : ℝ) < p)
  have hsmall : (M.primeFactors.filter (fun p : ℕ => ¬ (R : ℝ) < p)).card ≤ R := by
    calc (M.primeFactors.filter (fun p : ℕ => ¬ (R : ℝ) < p)).card ≤ (Finset.Icc 1 R).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_Icc]
          exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_lt.le, by exact_mod_cast not_lt.mp hp.2⟩
      _ = R := by simp
  set k₁ := (M.primeFactors.filter (fun p : ℕ => (R : ℝ) < p)).card
  set k₂ := (M.primeFactors.filter (fun p : ℕ => ¬ (R : ℝ) < p)).card
  have hk : (M.primeFactors.card : ℝ) = k₁ + k₂ := by exact_mod_cast hsplit.symm
  -- k₁ log R ≤ 5 log x, and log R ≥ 10 log 4 / ε
  have hk1 : (k₁ : ℝ) * Real.log 4 ≤ ε * Real.log x / 2 := by
    have h1 : (k₁ : ℝ) * (10 * Real.log 4 / ε) ≤ 5 * Real.log x := by
      calc (k₁ : ℝ) * (10 * Real.log 4 / ε) ≤ k₁ * Real.log R :=
            mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg _)
        _ ≤ Real.log M := hbig
        _ ≤ 5 * Real.log x := hlogM
    have h2 : (k₁ : ℝ) * (10 * Real.log 4) ≤ 5 * Real.log x * ε := by
      have := mul_le_mul_of_nonneg_right h1 hε.le
      calc (k₁ : ℝ) * (10 * Real.log 4) = k₁ * (10 * Real.log 4 / ε) * ε := by field_simp
        _ ≤ _ := this
    nlinarith
  have hk2 : (k₂ : ℝ) * Real.log 4 ≤ ε * Real.log x / 2 := by
    have h1 : (k₂ : ℝ) ≤ R := by exact_mod_cast hsmall
    have h2 : (R : ℝ) * Real.log 4 ≤ ε * Real.log x / 2 := by
      have := mul_le_mul_of_nonneg_left hlogx hε.le
      have e : ε * (2 * R * Real.log 4 / ε) = 2 * R * Real.log 4 := by field_simp
      rw [e] at this
      linarith
    calc (k₂ : ℝ) * Real.log 4 ≤ R * Real.log 4 := mul_le_mul_of_nonneg_right h1 h4.le
      _ ≤ _ := h2
  rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hxpos _), Real.log_pow,
    Real.log_rpow hxpos, hk]
  nlinarith
