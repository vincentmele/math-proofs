/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `CarmichaelShort.carmichael_iff_one_one`, Prove2Me theorem 0a7cd7d6-6492-5ff1-9ab1-f88644c34eed
  https://prove2.me/theorems/0a7cd7d6-6492-5ff1-9ab1-f88644c34eed
Submission d859ad97-a51f-4aec-aa41-ee4ab879247b by vincentmele,
  submitted 2026-12-22 22:28 UTC, accepted 2026-12-22 22:29 UTC.
Statement by vincentmele, published 2026-12-22 21:22 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 22:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_CarmichaelShort_carmichael_iff_one_one`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
set_option autoImplicit false

open Real Filter
open scoped Topology
open CarmichaelShort



private theorem korselt_lemma (n : ℕ) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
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


private theorem sqfree_of_carm (n : ℕ) (h : IsCarmichael n) (h1 : 1 < n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  obtain ⟨c, hc⟩ := hpp
  -- n = p * p * c ; m = p * c
  set m : ℕ := p * c with hm
  have hn : n = p * m := by rw [hc, hm]; ring
  have hp0 : 0 < p := hp.pos
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hn; omega
    · exact h0
  have hpm : p ∣ m := ⟨c, hm⟩
  have hcop1 : Nat.Coprime p (m + 1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := (Nat.dvd_add_right hpm).mp hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hcop2 : Nat.Coprime m (m + 1) := by simp
  have hcop : Nat.Coprime n (m + 1) := by
    rw [hn]; exact Nat.Coprime.mul hcop1 hcop2
  have hd : n ∣ (m + 1) ^ (n - 1) - 1 := (h (m + 1) (by omega) hcop).1
  have hle : 1 ≤ (m + 1) ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have hz : (n : ℤ) ∣ ((m : ℤ) + 1) ^ (n - 1) - 1 := by
    have := Int.natCast_dvd_natCast.mpr hd
    push_cast [Nat.cast_sub hle] at this
    exact this
  have hsq := sq_dvd_add_pow_sub_sub (m : ℤ) 1 (n - 1)
  have hnm : (n : ℤ) ∣ (m : ℤ) ^ 2 := ⟨c, by rw [hn, hm]; push_cast; ring⟩
  have h3 : (n : ℤ) ∣ ((1 : ℤ) + m) ^ (n - 1) - 1 ^ (n - 1 - 1) * m * ((n - 1 : ℕ) : ℤ) - 1 ^ (n - 1) :=
    dvd_trans hnm hsq
  simp only [one_pow, one_mul, add_comm (1 : ℤ) m] at h3
  have h4 : (n : ℤ) ∣ (m : ℤ) * ((n - 1 : ℕ) : ℤ) := by
    have := dvd_sub hz h3
    have e : ((m : ℤ) + 1) ^ (n - 1) - 1 - (((m : ℤ) + 1) ^ (n - 1) - (m : ℤ) * ((n - 1 : ℕ) : ℤ) - 1)
        = (m : ℤ) * ((n - 1 : ℕ) : ℤ) := by ring
    rwa [e] at this
  have h5 : (p : ℤ) * m ∣ ((n - 1 : ℕ) : ℤ) * m := by
    have e1 : (n : ℤ) = p * m := by rw [hn]; push_cast; ring
    rw [e1] at h4
    rwa [mul_comm (m : ℤ)] at h4
  have h6 : (p : ℤ) ∣ ((n - 1 : ℕ) : ℤ) :=
    (mul_dvd_mul_iff_right (by exact_mod_cast hm0.ne')).mp h5
  have h7 : p ∣ n - 1 := Int.natCast_dvd_natCast.mp h6
  have h8 : p ∣ n := ⟨m, hn⟩
  have h9 : p ∣ 1 := by
    have e : n = (n - 1) + 1 := by omega
    rw [e] at h8
    exact (Nat.dvd_add_right h7).mp h8
  exact hp.one_lt.ne' (Nat.dvd_one.mp h9)

private theorem dvd_of_carm (n : ℕ) (h : IsCarmichael n) (h1 : 1 < n) (hsq : Squarefree n)
    (p : ℕ) (hp : p ∈ n.primeFactors) : (p - 1) ∣ (n - 1) := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  haveI : Fact p.Prime := ⟨hpp⟩
  obtain ⟨m, hm⟩ := hpn
  have hpm : Nat.Coprime p m := by
    rw [hpp.coprime_iff_not_dvd]
    intro hd
    obtain ⟨d, hd⟩ := hd
    have : p * p ∣ n := ⟨d, by rw [hm, hd]; ring⟩
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hpp)
  have hord : orderOf g = p - 1 := by
    rw [hg, Nat.card_units, Nat.card_zmod]
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hpm (ZMod.val (g : ZMod p)) 1
  have hkp : (k : ZMod p) = (g : ZMod p) := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk1
    simpa using this
  have hkpn : ¬ p ∣ k := by
    intro hd
    have : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hkp] at this
    exact g.ne_zero this
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact absurd (h0 ▸ dvd_zero p) hkpn
    · exact h0
  have hc1 : Nat.Coprime p k := (hpp.coprime_iff_not_dvd).mpr hkpn
  have hc2 : Nat.Coprime m k := by
    have := Nat.ModEq.gcd_eq hk2
    exact Nat.Coprime.symm (by simpa [Nat.Coprime] using this)
  have hcop : Nat.Coprime n k := by
    rw [hm]; exact Nat.Coprime.mul hc1 hc2
  have hd : n ∣ k ^ (n - 1) - 1 := (h k hk0 hcop).1
  have hle : 1 ≤ k ^ (n - 1) := Nat.one_le_pow _ _ hk0
  have hdp : p ∣ k ^ (n - 1) - 1 := dvd_trans ⟨m, hm⟩ hd
  have hmod : k ^ (n - 1) ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' hle).mpr hdp).symm
  have hz : (g : ZMod p) ^ (n - 1) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa [hkp] using this
  have hu : g ^ (n - 1) = 1 := by
    apply Units.ext
    simpa using hz
  have := orderOf_dvd_of_pow_eq_one hu
  rwa [hord] at this

theorem _root_.P2MRelease.sol_CarmichaelShort_carmichael_iff_one_one (n : ℕ) : IsCarmichael n ↔ ABCarmichael.IsABCarmichael 1 1 n := by
  constructor
  · intro h
    have h1 : 1 < n := (h 1 le_rfl (Nat.coprime_one_right n)).2.2
    have hnp : ¬ n.Prime := (h 1 le_rfl (Nat.coprime_one_right n)).2.1
    have hsq := sqfree_of_carm n h h1
    refine ⟨h1, hnp, hsq, by omega, ?_⟩
    intro p hp
    have := dvd_of_carm n h h1 hsq p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have : ((p - 1 : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr this
    push_cast [Nat.cast_sub hp1, Nat.cast_sub h1.le] at this
    exact this
  · rintro ⟨h1, hnp, hsq, -, hk⟩
    apply korselt_lemma n hsq h1 hnp
    intro p hp
    have := hk p hp
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have h' : ((p - 1 : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hp1, Nat.cast_sub h1.le]
      simpa using this
    exact Int.natCast_dvd_natCast.mp h'
