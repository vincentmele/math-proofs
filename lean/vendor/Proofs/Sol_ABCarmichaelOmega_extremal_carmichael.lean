/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.extremal_carmichael`, Prove2Me theorem 14cdb0fe-224e-5491-8e98-cabc4d766142
  https://prove2.me/theorems/14cdb0fe-224e-5491-8e98-cabc4d766142
Submission 9eb7b04d-7229-43f3-b08c-8e12673afff0 by vincentmele,
  submitted 2026-12-25 04:41 UTC, accepted 2026-12-25 04:47 UTC.
Statement by vincentmele, published 2026-12-25 04:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_extremal_carmichael`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_p217d_omega_upper
import Theorems.Thm_ABCarmichaelOmega_p217d_largest_prime_lower
import Theorems.Thm_ABCarmichaelOmega_p217d_carmichael_family
open ABCarmichael
open ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_extremal_carmichael (hGRH : GRHStatement) :
    ((∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsABCarmichael 1 1 n →
        (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 + η) ∧
      (∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsABCarmichael 1 1 n ∧
        1 - η ≤ (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ∧
    ((∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsABCarmichael 1 1 n →
        1 - η ≤ Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ))) ∧
      (∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsABCarmichael 1 1 n ∧
        Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 1 + η)) := by
  -- one family of Carmichael numbers gives both conjuncts that rest on GRH
  have key : ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsABCarmichael 1 1 n ∧
      1 - η ≤ (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ∧
      Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 1 + η := by
    intro η hη N
    set η' : ℝ := min (η / (1 + η)) (1 / 2) with hη'
    have hη'0 : 0 < η' := lt_min (by positivity) (by norm_num)
    have hη'2 : η' ≤ 1 / 2 := min_le_right _ _
    have hη'1 : η' ≤ η / (1 + η) := min_le_left _ _
    have hη'η : η' ≤ η := hη'1.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
    have h1η' : 0 < 1 - η' := by linarith
    obtain ⟨K, hK⟩ := p217d_carmichael_family hGRH η' hη'0 hη'2
    obtain ⟨n, hcar, hcard, hlow, hup, hP⟩ := hK (max (max K N) 3) (le_trans (le_max_left _ _) (le_max_left _ _))
    set k : ℕ := max (max K N) 3 with hk
    have hk3 : 3 ≤ k := le_max_right _ _
    have hkN : N ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hLpos : 0 < Real.log (n : ℝ) := by linarith
    have hn0 : (0 : ℝ) < n := by
      by_contra h
      have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
      rw [this, Real.log_zero] at hLpos; exact lt_irrefl _ hLpos
    have hkn : N ≤ n := by
      have h1 : Real.log (n : ℝ) ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
      have h2 : (k : ℝ) < n := by linarith
      have : k < n := by exact_mod_cast h2
      omega
    have hll : Real.log (k : ℝ) ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log hkpos hlow
    refine ⟨n, hkn, hcar, ?_, ?_⟩
    · rw [hcard, le_div_iff₀ hLpos]
      have h2 : (1 - η') * Real.log (n : ℝ) ≤ k * Real.log (k : ℝ) := by
        have := hup
        rw [le_div_iff₀ h1η'] at this
        linarith
      have h3 : (k : ℝ) * Real.log (k : ℝ) ≤ k * Real.log (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hll hkpos.le
      nlinarith
    · rw [div_le_iff₀ (lt_of_lt_of_le hlogk hll)]
      have h2 : Real.log ((n.primeFactors.sup id : ℕ) : ℝ) ≤ Real.log (k : ℝ) / (1 - η') := hP
      rw [le_div_iff₀ h1η'] at h2
      have h3 : 1 ≤ (1 + η) * (1 - η') := by
        have : η' * (1 + η) ≤ η := by
          have := (le_div_iff₀ (show (0 : ℝ) < 1 + η by linarith)).1 hη'1
          linarith
        nlinarith
      nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro η hη
    obtain ⟨N, hN⟩ := p217d_omega_upper η hη
    exact ⟨N, fun n hn hc => hN n hn hc.2.2.1⟩
  · intro η hη N
    obtain ⟨n, hn, hc, h1, -⟩ := key η hη N
    exact ⟨n, hn, hc, h1⟩
  · intro η hη
    obtain ⟨N, hN⟩ := p217d_largest_prime_lower η hη
    exact ⟨N, fun n hn hc => hN n hn hc.2.2.1⟩
  · intro η hη N
    obtain ⟨n, hn, hc, -, h2⟩ := key η hη N
    exact ⟨n, hn, hc, h2⟩
