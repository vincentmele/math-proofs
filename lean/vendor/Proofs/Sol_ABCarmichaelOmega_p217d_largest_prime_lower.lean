/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217d_largest_prime_lower`, Prove2Me theorem 5890511b-bfc9-5cc8-a92e-879844149703
  https://prove2.me/theorems/5890511b-bfc9-5cc8-a92e-879844149703
Submission 4b1284e2-67df-440c-870f-9b28c450ccaa by vincentmele,
  submitted 2026-12-25 04:39 UTC, accepted 2026-12-25 04:40 UTC.
Statement by vincentmele, published 2026-12-25 04:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217d_largest_prime_lower`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p217d_le_four_pow_of_squarefree (n : ℕ) (hn : Squarefree n) :
    n ≤ 4 ^ (n.primeFactors.sup id) := by
  set P := n.primeFactors.sup id with hP
  have hsub : n.primeFactors ⊆ (Finset.range (P + 1)).filter Nat.Prime := by
    intro p hp
    have hpP : p ≤ P := Finset.le_sup (f := id) hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_of_mem_primeFactors hp⟩
  have hdvd : n ∣ primorial P := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
    rw [Nat.prod_primeFactors_of_squarefree hn] at this
    exact this
  exact (Nat.le_of_dvd (primorial_pos P) hdvd).trans (primorial_le_four_pow P)

end ABCarmichaelOmega

open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217d_largest_prime_lower (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Squarefree n →
    1 - η ≤ Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ)) := by
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hlim.eventually_ge_atTop (max 1 (Real.log (Real.log 4) / η)))
  refine ⟨max N 16, fun n hn hsq => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have ht := hN n hnN
  set P := n.primeFactors.sup id with hP
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs1 : 1 ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_left _ _) ht
  have hs0 : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hfour := p217d_le_four_pow_of_squarefree n hsq
  rw [← hP] at hfour
  have hPpos : 0 < P := by
    by_contra h
    have : P = 0 := by omega
    rw [this] at hfour; simp at hfour; omega
  have hPr : (0 : ℝ) < P := by exact_mod_cast hPpos
  have h1 : Real.log (n : ℝ) ≤ P * Real.log 4 := by
    have := Real.log_le_log hn0 (show (n : ℝ) ≤ 4 ^ P by exact_mod_cast hfour)
    rwa [Real.log_pow] at this
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h2 : Real.log (Real.log (n : ℝ)) ≤ Real.log P + Real.log (Real.log 4) := by
    rw [← Real.log_mul hPr.ne' h4.ne']
    exact Real.log_le_log hL0 (by linarith)
  have h3 : Real.log (Real.log 4) ≤ η * Real.log (Real.log (n : ℝ)) := by
    have := le_trans (le_max_right _ _) ht
    rw [div_le_iff₀ hη] at this
    linarith
  rw [le_div_iff₀ hs0]
  nlinarith
