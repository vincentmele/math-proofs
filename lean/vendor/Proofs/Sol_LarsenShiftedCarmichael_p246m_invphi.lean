/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_invphi`, Prove2Me theorem 26599099-e5c8-5e7b-b513-f72c9edde845
  https://prove2.me/theorems/26599099-e5c8-5e7b-b513-f72c9edde845
Submission f7a26ea4-8222-4181-8fc4-117dcae92927 by vincentmele,
  submitted 2026-12-29 17:45 UTC, accepted 2026-12-29 17:45 UTC.
Statement by vincentmele, published 2026-12-29 17:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_invphi`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

open Finset

namespace M32

private lemma prod_bound (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self _ _)
    have hsub : s ⊆ Finset.Ico 2 a := fun p hp =>
      Finset.mem_Ico.2 ⟨hs' p hp, hlt p hp⟩
    have hcard : s.card + 2 ≤ a := by
      have := Finset.card_le_card hsub
      simp at this; omega
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have h1 := ih hs'
    have hpos : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
    have ha1 : ((s.card : ℝ) + 1) ≤ (a : ℝ) - 1 := by
      have : ((s.card + 2 : ℕ) : ℝ) ≤ a := by exact_mod_cast hcard
      push_cast at this; linarith
    have hfac : 1 + 1 / ((a : ℝ) - 1) ≤ 1 + 1 / ((s.card : ℝ) + 1) := by
      gcongr
    have hP : 0 ≤ ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hs' p hp
      have : 0 < (p : ℝ) - 1 := by linarith
      positivity
    calc (1 + 1 / ((a : ℝ) - 1)) * ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 1))
        ≤ (1 + 1 / ((s.card : ℝ) + 1)) * ((s.card : ℝ) + 1) := by
          apply mul_le_mul hfac h1 hP (by positivity)
      _ = ((s.card + 1 : ℕ) : ℝ) + 1 := by
          field_simp
          push_cast; ring

private lemma inv_totient_le (n : ℕ) (hn : 1 ≤ n) :
    1 / (Nat.totient n : ℝ) ≤ (1 + (n.primeFactors.card : ℝ)) / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 hn
  have h := Nat.totient_mul_prod_primeFactors n
  have hP : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) := by
    apply Finset.prod_pos; intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) = ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub this]; simp
  have hRpos : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    apply Finset.prod_pos; intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have hreal : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      n * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h' := congrArg (fun m : ℕ => (m : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at h'
    rw [h']
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub this]; simp
  have hprod : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) =
      (∏ p ∈ n.primeFactors, (p : ℝ)) / ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hb := prod_bound n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [hprod] at hb
  have : 1 / (Nat.totient n : ℝ) = (1 / n) * ((∏ p ∈ n.primeFactors, (p : ℝ)) /
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
    field_simp
    nlinarith [hreal]
  rw [this, div_eq_mul_inv (1 + _)]
  rw [one_div, mul_comm]
  gcongr
  linarith

private lemma card_pf_le (n : ℕ) (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 3 / 2 * Real.log n := by
  have hd : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : 2 ^ n.primeFactors.card ≤ n := h1.trans (Nat.le_of_dvd hn hd)
  have h3 : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h2
  have := Real.log_two_gt_d9
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

end M32

open M32 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_invphi (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 3 * (1 + Real.log N) ^ 2 := by
  have hH : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have hlogN : 0 ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  calc ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient n : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 N, (3 / 2 * (1 + Real.log N)) * (1 / (n : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Icc] at hn
        refine (inv_totient_le n hn.1).trans ?_
        have h1 := card_pf_le n hn.1
        have hlog : Real.log n ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.1
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hnpos.le
        linarith
    _ = (3 / 2 * (1 + Real.log N)) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (3 / 2 * (1 + Real.log N)) * (1 + Real.log N) := by
        gcongr
    _ ≤ 3 * (1 + Real.log N) ^ 2 := by nlinarith
