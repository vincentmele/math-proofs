/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_prop8`, Prove2Me theorem a7f1501a-91e4-5926-a028-8af296318999
  https://prove2.me/theorems/a7f1501a-91e4-5926-a028-8af296318999
Submission a9312fb8-fa81-4035-a9ae-9a9890ce82b4 by vincentmele,
  submitted 2026-12-30 01:04 UTC, accepted 2026-12-30 01:06 UTC.
Statement by vincentmele, published 2026-12-30 00:49 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_prop8`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# Property 8: removing the prime factors of one divisor of `s(z)` (Larsen, p. 24)

Let `t'` be the least divisor of `N` exceeding `G`. Each `t'/p` (`p ∣ t'` prime) is a smaller divisor of `N`, so
`t'/p ≤ G`, and `t'/p ≥ 2^{ω(t')-1}`; so `ω(t') ≤ 1 + log₂ G`. Removing the elements of `Q₀` that divide `t'`, every
product `∏ Q` of the rest is prime to `t'`, so `gcd(N, ∏ Q) · t' ∣ N` and `gcd(N, ∏ Q) ≤ N/t' < N/G`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_prop8 (N : ℕ) (G : ℝ) (hG : 1 ≤ G) (hNG : G < N) (Q₀ : Finset ℕ)
    (hQ : ∀ q ∈ Q₀, q.Prime) :
    ∃ R ⊆ Q₀, (R.card : ℝ) ≤ 1 + Real.logb 2 G ∧
      ∀ Q ⊆ Q₀ \ R, (Nat.gcd N (∏ q ∈ Q, q) : ℝ) < N / G := by
  classical
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  set D : Finset ℕ := N.divisors.filter (fun d : ℕ => G < (d : ℝ)) with hD
  have hDne : D.Nonempty := ⟨N, Finset.mem_filter.2 ⟨Nat.mem_divisors_self N hN0.ne', hNG⟩⟩
  set t := D.min' hDne with ht
  have htD : t ∈ D := Finset.min'_mem D hDne
  have htN : t ∣ N := (Nat.mem_divisors.1 (Finset.mem_filter.1 htD).1).1
  have htG : G < t := (Finset.mem_filter.1 htD).2
  have htpos : 0 < t := Nat.pos_of_dvd_of_pos htN hN0
  have htmin : ∀ d : ℕ, d ∣ N → G < (d : ℝ) → t ≤ d := fun d hd hdG =>
    Finset.min'_le D d (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd, hN0.ne'⟩, hdG⟩)
  set R := Q₀.filter (fun q => q ∣ t) with hR
  refine ⟨R, Finset.filter_subset _ _, ?_, ?_⟩
  · -- |R| ≤ ω(t) ≤ 1 + log₂ G
    have hRsub : R ⊆ t.primeFactors := by
      intro q hq
      obtain ⟨hq0, hqt⟩ := Finset.mem_filter.1 hq
      exact Nat.mem_primeFactors.2 ⟨hQ q hq0, hqt, htpos.ne'⟩
    have hRc : R.card ≤ t.primeFactors.card := Finset.card_le_card hRsub
    have hω : (t.primeFactors.card : ℝ) ≤ 1 + Real.logb 2 G := by
      rcases Nat.eq_zero_or_pos t.primeFactors.card with h0 | hpos
      · rw [h0, Nat.cast_zero]
        have : 0 ≤ Real.logb 2 G := Real.logb_nonneg (by norm_num) hG
        linarith
      · obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpt : p ∣ t := Nat.dvd_of_mem_primeFactors hp
        -- the product of the other prime factors divides t/p
        have hrad : (∏ r ∈ t.primeFactors.erase p, r) * p ∣ t := by
          rw [Finset.prod_erase_mul _ _ hp]
          exact Nat.prod_primeFactors_dvd t
        have hdvd : (∏ r ∈ t.primeFactors.erase p, r) ∣ t / p := Nat.dvd_div_of_mul_dvd (by rw [Nat.mul_comm]; exact hrad)
        have htp_lt : t / p < t := Nat.div_lt_self htpos hpp.one_lt
        have htpN : t / p ∣ N := (Nat.div_dvd_of_dvd hpt).trans htN
        have htpG : ((t / p : ℕ) : ℝ) ≤ G := by
          by_contra h
          push Not at h
          have := htmin (t / p) htpN h
          omega
        have htp_pos : 0 < t / p := Nat.div_pos (Nat.le_of_dvd htpos hpt) hpp.pos
        have h2 : 2 ^ (t.primeFactors.erase p).card ≤ ∏ r ∈ t.primeFactors.erase p, r := by
          calc 2 ^ (t.primeFactors.erase p).card = ∏ r ∈ t.primeFactors.erase p, 2 := by
                rw [Finset.prod_const]
            _ ≤ ∏ r ∈ t.primeFactors.erase p, r := Finset.prod_le_prod' fun r hr =>
                (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).two_le
        have h3 : ∏ r ∈ t.primeFactors.erase p, r ≤ t / p := Nat.le_of_dvd htp_pos hdvd
        have hcard : (t.primeFactors.erase p).card = t.primeFactors.card - 1 := Finset.card_erase_of_mem hp
        have h4 : (2 : ℝ) ^ (t.primeFactors.card - 1) ≤ G := by
          have : 2 ^ (t.primeFactors.card - 1) ≤ t / p := by rw [← hcard]; exact h2.trans h3
          calc (2 : ℝ) ^ (t.primeFactors.card - 1) = ((2 ^ (t.primeFactors.card - 1) : ℕ) : ℝ) := by
                push_cast; ring
            _ ≤ ((t / p : ℕ) : ℝ) := by exact_mod_cast this
            _ ≤ G := htpG
        have h5 : ((t.primeFactors.card - 1 : ℕ) : ℝ) ≤ Real.logb 2 G := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]
          exact h4
        have : ((t.primeFactors.card - 1 : ℕ) : ℝ) = (t.primeFactors.card : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        linarith
    calc (R.card : ℝ) ≤ t.primeFactors.card := by exact_mod_cast hRc
      _ ≤ 1 + Real.logb 2 G := hω
  · intro Q hQsub
    set g := Nat.gcd N (∏ q ∈ Q, q) with hg
    have hcop : Nat.Coprime g t := by
      refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right N _) ?_
      refine Nat.Coprime.prod_left fun q hq => ?_
      have hqQ := hQsub hq
      obtain ⟨hq0, hqR⟩ := Finset.mem_sdiff.1 hqQ
      rw [Nat.Prime.coprime_iff_not_dvd (hQ q hq0)]
      intro hqt
      exact hqR (Finset.mem_filter.2 ⟨hq0, hqt⟩)
    have hgt : g * t ∣ N := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (Nat.gcd_dvd_left _ _) htN
    have hle : g * t ≤ N := Nat.le_of_dvd hN0 hgt
    have hGpos : (0 : ℝ) < G := by linarith
    have htr : (0 : ℝ) < t := by exact_mod_cast htpos
    rw [lt_div_iff₀ hGpos]
    calc (g : ℝ) * G < g * t := by
          rcases Nat.eq_zero_or_pos g with h0 | hpos
          · exfalso
            have := Nat.gcd_pos_of_pos_left (∏ q ∈ Q, q) hN0
            rw [← hg] at this; omega
          · have : (0 : ℝ) < g := by exact_mod_cast hpos
            exact mul_lt_mul_of_pos_left htG this
      _ ≤ N := by exact_mod_cast hle
