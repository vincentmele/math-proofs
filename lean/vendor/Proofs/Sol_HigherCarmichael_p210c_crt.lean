/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210c_crt`, Prove2Me theorem fe37effd-4328-5ec5-b5fd-646688949ce5
  https://prove2.me/theorems/fe37effd-4328-5ec5-b5fd-646688949ce5
Submission 7f903a81-38fd-404e-9a20-573909b96824 by vincentmele,
  submitted 2026-12-24 17:05 UTC, accepted 2026-12-24 17:05 UTC.
Statement by vincentmele, published 2026-12-24 17:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210c_crt`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology
open Function

theorem _root_.P2MRelease.sol_HigherCarmichael_p210c_crt (Q : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ p ∈ Q, m p ≠ 0)
    (hc : ∀ p ∈ Q, ∀ q ∈ Q, p ≡ q [MOD Nat.gcd (m p) (m q)]) :
    ∃ g : ℕ, ∀ p ∈ Q, g ≡ p [MOD m p] := by
  classical
  set T : Finset ℕ := Q.biUnion (fun p => (m p).primeFactors) with hT
  have hrep : ∀ ℓ : ℕ, ∃ r : ℕ, ℓ ∈ T → r ∈ Q ∧ ∀ q ∈ Q, (m q).factorization ℓ ≤ (m r).factorization ℓ := by
    intro ℓ
    by_cases hℓ : ℓ ∈ T
    · have hne : Q.Nonempty := by
        obtain ⟨p, hp, _⟩ := Finset.mem_biUnion.mp hℓ
        exact ⟨p, hp⟩
      obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image Q (fun q => (m q).factorization ℓ) hne
      exact ⟨r, fun _ => ⟨hr, hmax⟩⟩
    · exact ⟨0, fun h => absurd h hℓ⟩
  choose rep hrep using hrep
  have hs : ∀ ℓ ∈ T, (fun ℓ => ℓ ^ (m (rep ℓ)).factorization ℓ) ℓ ≠ 0 := by
    intro ℓ hℓ
    obtain ⟨p, hp, hpℓ⟩ := Finset.mem_biUnion.mp hℓ
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hpℓ).ne_zero
  have pp : Set.Pairwise (T : Set ℕ) (Nat.Coprime on (fun ℓ => ℓ ^ (m (rep ℓ)).factorization ℓ)) := by
    intro ℓ hℓ ℓ' hℓ' hne
    have p1 : ℓ.Prime := by
      obtain ⟨p, hp, hpℓ⟩ := Finset.mem_biUnion.mp hℓ
      exact Nat.prime_of_mem_primeFactors hpℓ
    have p2 : ℓ'.Prime := by
      obtain ⟨p, hp, hpℓ⟩ := Finset.mem_biUnion.mp hℓ'
      exact Nat.prime_of_mem_primeFactors hpℓ
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes p1 p2).mpr hne)
  obtain ⟨g, hg⟩ := Nat.chineseRemainderOfFinset (fun ℓ => rep ℓ)
    (fun ℓ => ℓ ^ (m (rep ℓ)).factorization ℓ) T hs pp
  refine ⟨g, fun p hp => ?_⟩
  have hdvd : m p ∣ (↑p - ↑g : ℤ).natAbs := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro ℓ k hℓ hk
    have hℓ' : ℓ.Prime := hℓ
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    have hℓm : ℓ ∈ (m p).primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hℓ', (dvd_pow_self ℓ hkpos.ne').trans hk, hm p hp⟩
    have hℓT : ℓ ∈ T := Finset.mem_biUnion.mpr ⟨p, hp, hℓm⟩
    obtain ⟨hr, hmax⟩ := hrep ℓ hℓT
    have hkle : k ≤ (m p).factorization ℓ := (hℓ'.pow_dvd_iff_le_factorization (hm p hp)).mp hk
    have hkE : k ≤ (m (rep ℓ)).factorization ℓ := hkle.trans (hmax p hp)
    have h1 : g ≡ rep ℓ [MOD ℓ ^ k] :=
      (hg ℓ hℓT).of_dvd (pow_dvd_pow ℓ hkE)
    have hgcd : ℓ ^ k ∣ Nat.gcd (m (rep ℓ)) (m p) :=
      Nat.dvd_gcd ((pow_dvd_pow ℓ hkE).trans (Nat.ordProj_dvd _ _)) hk
    have h2 : rep ℓ ≡ p [MOD ℓ ^ k] := (hc _ hr p hp).of_dvd hgcd
    have h3 : g ≡ p [MOD ℓ ^ k] := h1.trans h2
    exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp h3)
  apply Nat.modEq_iff_dvd.mpr
  exact Int.natCast_dvd.mpr hdvd
