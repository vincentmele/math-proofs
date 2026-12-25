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
