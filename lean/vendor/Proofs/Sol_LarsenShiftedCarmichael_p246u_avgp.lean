/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_avgp`, Prove2Me theorem 94d1286c-7f6a-5b95-9e47-434657fb0708
  https://prove2.me/theorems/94d1286c-7f6a-5b95-9e47-434657fb0708
Submission 9de73f51-0e01-4493-baec-1b01f11465c4 by vincentmele,
  submitted 2026-12-30 02:19 UTC, accepted 2026-12-30 02:20 UTC.
Statement by vincentmele, published 2026-12-30 02:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_avgp`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Averaging a sum over moduli `2pd` over primes `p`

For `p` in the exceptional set, `1/p < (B/x) F_p` with `F_p = Σ_{q ≤ X, 2pd ∣ q} f(q)`; summing over `p` and
exchanging the sums, each `q ≤ X` is counted once for each prime `p > Z` dividing it, and there are at most
`log X / log Z` of those.
-/

namespace P246uAvgp

open Finset

private lemma card_prime_dvd_le (P : Finset ℕ) (Z : ℝ) (hZ : 1 < Z) (hP : ∀ p ∈ P, p.Prime ∧ Z < p) (q : ℕ)
    (hq : 1 ≤ q) : ((P.filter fun p => p ∣ q).card : ℝ) * Real.log Z ≤ Real.log q := by
  set S := P.filter fun p => p ∣ q with hS
  have hsub : S ⊆ q.primeFactors := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.2 ⟨(hP p hp.1).1, hp.2, by omega⟩
  have hdvd : ∏ p ∈ S, p ∣ q :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd q)
  have hle : (∏ p ∈ S, p : ℕ) ≤ q := Nat.le_of_dvd (by omega) hdvd
  have hZpow : Z ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by linarith)
    intro p hp
    exact le_of_lt (hP p (Finset.mem_filter.1 hp).1).2
  have hprodR : (∏ p ∈ S, (p : ℝ)) ≤ q := by
    have : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ q := by exact_mod_cast hle
    rwa [Nat.cast_prod] at this
  have hZ0 : 0 < Z := by linarith
  have h1 : Real.log (Z ^ S.card) ≤ Real.log q :=
    Real.log_le_log (by positivity) (hZpow.trans hprodR)
  rw [Real.log_pow] at h1
  exact h1

end P246uAvgp

open P246uAvgp Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_avgp (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) (X d : ℕ) (Z : ℝ) (hZ : 1 < Z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Z < p) (B x : ℝ) (hB : 0 < B) (hx : 0 < x) :
    ∑ p ∈ P.filter (fun p => x / (p * B) <
        ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * p * d ∣ q), f q), (1 : ℝ) / p ≤
      B * (Real.log X / Real.log Z) / x * ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * d ∣ q), f q := by
  have hlogZ : 0 < Real.log Z := Real.log_pos hZ
  set F : ℕ → ℝ := fun p => ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * p * d ∣ q), f q with hF
  have hF0 : ∀ p, 0 ≤ F p := fun p => Finset.sum_nonneg fun q _ => hf q
  -- each exceptional `p` has `1/p ≤ (B/x) F_p`
  have h1 : ∑ p ∈ P.filter (fun p => x / (p * B) < F p), (1 : ℝ) / p ≤ ∑ p ∈ P, B / x * F p := by
    calc ∑ p ∈ P.filter (fun p => x / (p * B) < F p), (1 : ℝ) / p
        ≤ ∑ p ∈ P.filter (fun p => x / (p * B) < F p), B / x * F p := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_filter] at hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp.1).1.pos
          have := hp.2
          rw [div_lt_iff₀ (by positivity)] at this
          rw [div_le_iff₀ hp0]
          have e : B / x * F p * p = (F p * (p * B)) / x := by ring
          rw [e, le_div_iff₀ hx]
          linarith
      _ ≤ ∑ p ∈ P, B / x * F p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p _ _ => mul_nonneg (by positivity) (hF0 p))
  -- exchange the sums
  have h2 : ∑ p ∈ P, F p = ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * d ∣ q),
      f q * ((P.filter fun p => 2 * p * d ∣ q).card : ℝ) := by
    have e : ∀ p ∈ P, F p = ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * d ∣ q),
        (if 2 * p * d ∣ q then f q else 0) := by
      intro p _
      rw [hF]; simp only
      rw [Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro q _
      by_cases h1 : 2 * p * d ∣ q
      · have h2 : 2 * d ∣ q := (Dvd.intro (p) (by ring)).trans h1
        simp [h1, h2]
      · simp [h1]
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : ∀ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * d ∣ q),
      ((P.filter fun p => 2 * p * d ∣ q).card : ℝ) ≤ Real.log X / Real.log Z := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    have hsub : (P.filter fun p => 2 * p * d ∣ q) ⊆ P.filter fun p => p ∣ q := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, (Dvd.intro (2 * d) (by ring)).trans hp.2⟩
    have hc := card_prime_dvd_le P Z hZ hP q hq.1.1
    have hlq : Real.log q ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast hq.1.1) (by exact_mod_cast hq.1.2)
    rw [le_div_iff₀ hlogZ]
    have : ((P.filter fun p => 2 * p * d ∣ q).card : ℝ) ≤ ((P.filter fun p => p ∣ q).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    nlinarith
  have h4 : ∑ p ∈ P, F p ≤ (Real.log X / Real.log Z) *
      ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * d ∣ q), f q := by
    rw [h2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro q hq
    rw [mul_comm (Real.log X / Real.log Z)]
    exact mul_le_mul_of_nonneg_left (h3 q hq) (hf q)
  calc _ ≤ ∑ p ∈ P, B / x * F p := h1
    _ = B / x * ∑ p ∈ P, F p := by rw [Finset.mul_sum]
    _ ≤ B / x * ((Real.log X / Real.log Z) * ∑ q ∈ (Finset.Icc 1 X).filter (fun q => 2 * d ∣ q), f q) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring
