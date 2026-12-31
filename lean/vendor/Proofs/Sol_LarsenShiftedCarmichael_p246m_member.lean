/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246m_member`, Prove2Me theorem 631e5019-794c-5963-96af-6746dcfc90f9
  https://prove2.me/theorems/631e5019-794c-5963-96af-6746dcfc90f9
Submission f77e83b5-1a4e-4054-add7-eb0fbb338226 by vincentmele,
  submitted 2026-12-29 17:52 UTC, accepted 2026-12-29 17:53 UTC.
Statement by vincentmele, published 2026-12-29 17:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 17:53 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_member`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246m_member (K : ℕ) (c : ℤ) (hc4 : c % 4 = 3) (y ι : ℝ) (p k : ℕ) (hp : p.Prime)
    (hk1 : 1 < k) (hpk : ¬ p ∣ k) (hsq : Squarefree k) (hpr : (2 * p * k + 1).Prime)
    (hcong : ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)])
    (hy : ((2 * p * k + 1 : ℕ) : ℝ) ≤ y) (hpW : y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hkW : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ)) :
    (2 * p * k + 1).Prime ∧ ((2 * p * k + 1 : ℕ) : ℝ) ≤ y ∧
      ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD ((4 * K : ℕ) : ℤ)] ∧
      Odd ((2 * p * k + 1 - 1) / 2) ∧ Squarefree ((2 * p * k + 1 - 1) / 2) ∧
      2 ≤ ((2 * p * k + 1 - 1) / 2).primeFactors.card ∧
      ∀ ℓ ∈ ((2 * p * k + 1 - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (ℓ : ℝ) := by
  have hm : (2 * p * k + 1 - 1) / 2 = p * k := by
    have : 2 * p * k = 2 * (p * k) := by ring
    omega
  rw [hm]
  have hp0 : p ≠ 0 := hp.ne_zero
  have hk0 : k ≠ 0 := by omega
  refine ⟨hpr, hy, hcong, ?_, ?_, ?_, ?_⟩
  · -- oddness from the congruence modulo 4
    have h4 : ((2 * p * k + 1 : ℕ) : ℤ) ≡ c [ZMOD 4] :=
      Int.ModEq.of_dvd ⟨K, by push_cast; ring⟩ hcong
    have h5 : ((2 * p * k + 1 : ℕ) : ℤ) % 4 = 3 := by
      have := h4; unfold Int.ModEq at this; omega
    have h6 : (2 * p * k + 1) % 4 = 3 := by omega
    have : 2 * p * k = 2 * (p * k) := by ring
    rw [Nat.odd_iff]
    omega
  · rw [Nat.squarefree_mul_iff]
    exact ⟨(Nat.Prime.coprime_iff_not_dvd hp).2 hpk, hp.squarefree, hsq⟩
  · have hmin : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hne : p ≠ k.minFac := by
      intro h
      exact hpk (h ▸ Nat.minFac_dvd k)
    have hsub : ({p, k.minFac} : Finset ℕ) ⊆ (p * k).primeFactors := by
      intro ℓ hℓ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rw [Nat.mem_primeFactors]
      rcases hℓ with rfl | rfl
      · exact ⟨hp, dvd_mul_right _ _, by positivity⟩
      · exact ⟨hmin, (Nat.minFac_dvd k).trans (dvd_mul_left _ _), by positivity⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  · intro ℓ hℓ
    rw [Nat.primeFactors_mul hp0 hk0, Finset.mem_union] at hℓ
    rcases hℓ with h | h
    · rw [hp.primeFactors, Finset.mem_singleton] at h
      subst h; exact hpW
    · exact hkW ℓ (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
