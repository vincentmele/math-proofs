/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.korselt_lemma`, Prove2Me theorem 978554e8-1656-5a76-9073-e81c89c11fee
  https://prove2.me/theorems/978554e8-1656-5a76-9073-e81c89c11fee
Submission 79cc88ad-f290-4739-81d5-0581767a9e23 by vincentmele,
  submitted 2026-12-22 22:27 UTC, accepted 2026-12-22 22:28 UTC.
Statement by vincentmele, published 2026-12-22 21:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 22:28 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_korselt_lemma`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



theorem _root_.P2MRelease.sol_CarmichaelShort_korselt_lemma (n : ℕ) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) : IsCarmichael n := by
  intro b hb hcop
  refine ⟨?_, hnp, h1⟩
  show n ∣ b ^ (n - 1) - 1
  have hn0 : n ≠ 0 := by omega
  have hprod : ∏ p ∈ n.primeFactors, p ∣ b ^ (n - 1) - 1 := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hpb : p.Coprime b := Nat.Coprime.coprime_dvd_left hpn hcop
      obtain ⟨k, hkk⟩ := hk p hp
      have hf : b ^ (p - 1) ≡ 1 [MOD p] := by
        have := Nat.ModEq.pow_totient hpb.symm
        rwa [Nat.totient_prime hpp] at this
      have h2 : b ^ (n - 1) ≡ 1 [MOD p] := by
        rw [hkk, pow_mul]
        simpa using hf.pow k
      have hle : 1 ≤ b ^ (n - 1) := Nat.one_le_pow _ _ hb
      exact (Nat.modEq_iff_dvd' hle).mp h2.symm
  rwa [Nat.prod_primeFactors_of_squarefree hsq] at hprod
