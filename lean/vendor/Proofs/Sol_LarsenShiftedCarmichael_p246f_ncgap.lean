/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246f_ncgap`, Prove2Me theorem 851a6b7b-6192-5994-a37a-426ccfefaab6
  https://prove2.me/theorems/851a6b7b-6192-5994-a37a-426ccfefaab6
Submission c5f33c25-2605-4a04-b20d-528c9b2ce629 by vincentmele,
  submitted 2026-12-30 05:10 UTC, accepted 2026-12-30 05:12 UTC.
Statement by vincentmele, published 2026-12-30 04:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_ncgap`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
/-! Closing the gap `R₁ ≤ s < R₂`. For `s < R₁` this is `hNC`. Otherwise a character `χ ≠ 1` with
`χ^s = 1` has order `s` (`s` prime), and `χ^{#(ZMod k)ˣ} = 1` (`MulChar.pow_card_eq_one`), so
`s ∣ φ(k) = φ(k/2)` (`k = 2n`, `n` odd). By Euler's product `φ(n) = ∏ ℓ^(e-1)(ℓ-1)`, either `s = ℓ` for a
prime `ℓ ∣ n` (then `s ≥ R₂` by `hbig`, contradiction) or `s ∣ ℓ - 1` for an odd prime `ℓ ∣ k`
(excluded by `hgap`, since `R₁ ≤ s ≤ R₂`). -/

namespace P246fNcgap

/-- A prime dividing `φ(n)` is a prime factor `ℓ` of `n` or divides `ℓ - 1` for one. -/
private lemma prime_dvd_totient (n s : ℕ) (hn : n ≠ 0) (hs : s.Prime) (hd : s ∣ Nat.totient n) :
    ∃ ℓ ∈ n.primeFactors, s = ℓ ∨ s ∣ ℓ - 1 := by
  rw [Nat.totient_eq_prod_factorization hn] at hd
  obtain ⟨ℓ, hℓ, hdiv⟩ := (Nat.Prime.prime hs).dvd_finsuppProd_iff.mp hd
  rw [Nat.support_factorization] at hℓ
  refine ⟨ℓ, hℓ, ?_⟩
  rcases (Nat.Prime.dvd_mul hs).mp hdiv with h | h
  · left
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
    exact (Nat.prime_dvd_prime_iff_eq hs hℓp).mp (hs.dvd_of_dvd_pow h)
  · right
    exact h

end P246fNcgap

open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246f_ncgap (k : ℕ) (hk : 0 < k) (hk4 : k % 4 = 2) (R₁ R₂ : ℝ)
    (hbig : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k / 2 → R₂ ≤ (ℓ : ℝ))
    (hgap : ∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 → ∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1)
    (C : Finset ℕ) (D : ℝ)
    (hNC : ∀ r : ℕ, r.Prime → 3 ≤ r → (r : ℝ) < R₁ → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ r = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ)) :
    ∀ s : ℕ, s.Prime → 3 ≤ s → (s : ℝ) < R₂ → ∀ χ : DirichletCharacter ℂ k, χ ≠ 1 → χ ^ s = 1 →
      ∀ z : ℂ, (C.card : ℝ) ≤ D * ((C.filter fun p : ℕ => χ (p : ZMod k) ≠ z).card : ℝ) := by
  intro s hs hs3 hsR₂ χ hχ hχs z
  by_cases hsR₁ : (s : ℝ) < R₁
  · exact hNC s hs hs3 hsR₁ χ hχ hχs z
  exfalso
  replace hsR₁ : R₁ ≤ (s : ℝ) := not_lt.mp hsR₁
  have : NeZero k := ⟨by omega⟩
  have hord : orderOf χ = s := by
    have h1 : orderOf χ ∣ s := orderOf_dvd_of_pow_eq_one hχs
    rcases (Nat.dvd_prime hs).mp h1 with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hχ
    · exact h
  have htot : s ∣ Nat.totient k := by
    rw [← hord, ← ZMod.card_units_eq_totient k]
    exact orderOf_dvd_of_pow_eq_one (MulChar.pow_card_eq_one χ)
  obtain ⟨n, hn⟩ : ∃ n, n = k / 2 := ⟨k / 2, rfl⟩
  rw [← hn] at hbig
  have hk2 : k = 2 * n := by omega
  have hnodd : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hn0 : n ≠ 0 := by omega
  rw [hk2, Nat.totient_two_mul_of_odd hnodd] at htot
  obtain ⟨ℓ, hℓ, hcase⟩ := P246fNcgap.prime_dvd_totient n s hn0 hs htot
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have hℓn : ℓ ∣ n := Nat.dvd_of_mem_primeFactors hℓ
  rcases hcase with h | h
  · have h2 := hbig ℓ hℓp hℓn
    rw [← h] at h2
    linarith
  · have hℓk : ℓ ∈ k.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hℓp, ?_, by omega⟩
      rw [hk2]
      exact Dvd.dvd.mul_left hℓn 2
    have hℓ2 : ℓ ≠ 2 := by
      intro hl
      rw [hl] at hℓn
      obtain ⟨c, hc⟩ := hℓn
      omega
    exact hgap ℓ hℓk hℓ2 s hs hsR₁ hsR₂.le h
