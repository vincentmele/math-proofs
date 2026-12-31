/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_mult`, Prove2Me theorem c08aef5e-329a-550e-898f-6182cf539a9d
  https://prove2.me/theorems/c08aef5e-329a-550e-898f-6182cf539a9d
Submission 4c200904-c135-4709-a4d3-7c9a55e5b0c6 by vincentmele,
  submitted 2026-12-29 17:51 UTC, accepted 2026-12-29 17:52 UTC.
Statement by vincentmele, published 2026-12-29 17:44 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:52 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_mult`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace M32g

private lemma few_primes (z : ℝ) (m : ℕ) (hm : 0 < m) (hmz : (m : ℝ) < (z / 2) ^ 4) (hz : 0 < z)
    (G : Finset ℕ) (hG : ∀ p ∈ G, p.Prime ∧ z / 2 ≤ (p : ℝ)) :
    (G.filter (fun p => p ∣ m)).card ≤ 3 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show 4 ≤ (G.filter (fun p => p ∣ m)).card by omega)
  have hprod : ∏ p ∈ t, p ∣ m := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hG p (Finset.mem_filter.1 (hts hp)).1).1.prime
    · intro p hp
      exact (Finset.mem_filter.1 (hts hp)).2
  have h1 : ∏ p ∈ t, p ≤ m := Nat.le_of_dvd hm hprod
  have h2 : ((∏ p ∈ t, p : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
  push_cast at h2
  have h3 : (z / 2) ^ t.card ≤ ∏ p ∈ t, (p : ℝ) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp
      exact (hG p (Finset.mem_filter.1 (hts hp)).1).2
  rw [htc] at h3
  linarith

end M32g

open M32g in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_mult (z : ℝ) (hz : 0 < z) (G : Finset ℕ) (hG : ∀ p ∈ G, p.Prime ∧ z / 2 ≤ (p : ℝ))
    (M : ℕ) (hM : (M : ℝ) < (z / 2) ^ 4) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ p ∈ G, ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q), f q ≤
      3 * ∑ q ∈ Finset.Icc 1 M, f q := by
  classical
  have h1 : ∀ p ∈ G, ∑ q ∈ (Finset.Icc 1 M).filter (fun q => 2 * p ∣ q), f q =
      ∑ q ∈ Finset.Icc 1 M, if 2 * p ∣ q then f q else 0 := by
    intro p _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hq' := Finset.mem_Icc.1 hq
  have hqz : (q : ℝ) < (z / 2) ^ 4 := by
    have : (q : ℝ) ≤ M := by exact_mod_cast hq'.2
    linarith
  have hfew := few_primes z q (by omega) hqz hz G hG
  have hsub : G.filter (fun p => 2 * p ∣ q) ⊆ G.filter (fun p => p ∣ q) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, (Dvd.intro_left 2 rfl).trans hp.2⟩
  have hc : ((G.filter (fun p => 2 * p ∣ q)).card : ℝ) ≤ 3 := by
    have := (Finset.card_le_card hsub).trans hfew
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hc (hf q)
