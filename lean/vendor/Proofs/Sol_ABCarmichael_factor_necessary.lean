/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.factor_necessary`, Prove2Me theorem 38196c90-a743-5aeb-9e9a-8e1966192215
  https://prove2.me/theorems/38196c90-a743-5aeb-9e9a-8e1966192215
Submission 05552171-cb8f-4522-8497-8a2ab0d077b1 by vincentmele,
  submitted 2026-12-22 21:23 UTC, accepted 2026-12-22 21:24 UTC.
Statement by vincentmele, published 2026-12-22 20:38 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-22 21:24 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_factor_necessary`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_odd_prime (n : ℕ) (h1 : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) :
    ∃ p ∈ n.primeFactors, Odd p := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime hn1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hmne : m ≠ 1 := by
    rintro rfl
    apply hnp
    have : n = p := by rw [hm]; ring
    rw [this]; exact hpp
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  set q := m.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime hmne
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hpq : p ≠ q := by
    intro h
    have h2 : p * p ∣ n := by
      rw [hm]; exact Nat.mul_dvd_mul_left p (h ▸ hqm)
    have := hsq p h2
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp this)
  have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, Nat.minFac_dvd n, hn0⟩
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, hqm.trans ⟨p, by rw [hm]; ring⟩, hn0⟩
  by_cases hp2 : p = 2
  · exact ⟨q, hqn, hqp.odd_of_ne_two (by omega)⟩
  · exact ⟨p, hpn, hpp.odd_of_ne_two hp2⟩

private lemma p186_dvd_iff (a b : ℤ) (n : ℕ) (hn : IsABCarmichael a b n) (p : ℕ) (hp : p ∈ n.primeFactors)
    (ℓ : ℕ) (hl : (ℓ : ℤ) ∣ (p : ℤ) - a) : ((ℓ : ℤ) ∣ b ↔ ℓ ∣ n) := by
  obtain ⟨_, _, _, _, hdiv⟩ := hn
  have h := hl.trans (hdiv p hp)
  rw [← Int.natCast_dvd_natCast]
  constructor
  · intro hb
    have := dvd_add h hb
    simpa using this
  · intro hn'
    have := dvd_sub hn' h
    simpa using this

private lemma p186_forced (a b : ℤ) (n : ℕ) (hn : IsABCarmichael a b n) :
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → (ℓ : ℤ) ∣ b → ℓ ∣ n) ∧
    (∀ p ∈ n.primeFactors, Nat.Coprime n b.natAbs → Int.gcd ((p : ℤ) - a) b = 1) ∧
    (∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → ℓ ∣ n → (ℓ : ℤ) ∣ b) ∧
    (Odd a → (2 : ℤ) ∣ (n : ℤ) - b) ∧
    (Even a → Odd b → Odd n) ∧
    (Nat.Coprime n b.natAbs → (Even a ∨ Odd b) ∧ Odd n) := by
  have hn0 := hn
  obtain ⟨h1, hnp, hsq, hnb, hdiv⟩ := hn
  have hF1 : ∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → (ℓ : ℤ) ∣ b → ℓ ∣ n :=
    fun p hp ℓ _ hl hb => (p186_dvd_iff a b n hn0 p hp ℓ hl).mp hb
  have hF3 : ∀ p ∈ n.primeFactors, ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ (p : ℤ) - a → ℓ ∣ n → (ℓ : ℤ) ∣ b :=
    fun p hp ℓ _ hl hb => (p186_dvd_iff a b n hn0 p hp ℓ hl).mpr hb
  have hF2 : ∀ p ∈ n.primeFactors, Nat.Coprime n b.natAbs → Int.gcd ((p : ℤ) - a) b = 1 := by
    intro p hp hcop
    by_contra hne
    obtain ⟨ℓ, hl, hld⟩ := Nat.exists_prime_and_dvd hne
    have h1' : (ℓ : ℤ) ∣ (p : ℤ) - a := (Int.natCast_dvd_natCast.mpr hld).trans (Int.gcd_dvd_left _ _)
    have h2' : (ℓ : ℤ) ∣ b := (Int.natCast_dvd_natCast.mpr hld).trans (Int.gcd_dvd_right _ _)
    have hln : ℓ ∣ n := hF1 p hp ℓ hl h1' h2'
    have hlb : ℓ ∣ b.natAbs := Int.natCast_dvd.mp h2'
    have := Nat.eq_one_of_dvd_coprimes hcop hln hlb
    exact hl.one_lt.ne' this
  obtain ⟨p, hp, hpodd⟩ := p186_odd_prime n h1 hnp hsq
  have hF4 : Odd a → (2 : ℤ) ∣ (n : ℤ) - b := by
    intro ha
    have h := hdiv p hp
    have hp' : (2 : ℤ) ∣ (p : ℤ) - a := by
      obtain ⟨k, hk⟩ := hpodd
      obtain ⟨j, hj⟩ := ha
      exact ⟨k - j, by push_cast [hk]; omega⟩
    exact hp'.trans h
  have hF5 : Even a → Odd b → Odd n := by
    intro ha hb
    by_contra hno
    have hne : Even n := Nat.not_odd_iff_even.mp hno
    have h2 : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hne, by omega⟩
    have h := hdiv 2 h2
    have h2a : (2 : ℤ) ∣ 2 - a := by
      obtain ⟨k, hk⟩ := ha
      exact ⟨1 - k, by omega⟩
    have h' := h2a.trans h
    obtain ⟨j, hj⟩ := hb
    obtain ⟨i, hi⟩ := hne
    obtain ⟨c, hc⟩ := h'
    push_cast at hc
    omega
  refine ⟨hF1, hF2, hF3, hF4, hF5, ?_⟩
  intro hcop
  have hodd : Odd n := by
    by_contra hno
    have hne : Even n := Nat.not_odd_iff_even.mp hno
    have h2n : 2 ∣ n := even_iff_two_dvd.mp hne
    rcases Int.even_or_odd b with hb | hb
    · have h2b : 2 ∣ b.natAbs := by
        have : (2 : ℤ) ∣ b := even_iff_two_dvd.mp hb
        exact Int.natCast_dvd.mp (by exact_mod_cast this)
      have := Nat.eq_one_of_dvd_coprimes hcop h2n h2b
      omega
    · rcases Int.even_or_odd a with ha | ha
      · exact hno (hF5 ha hb)
      · have h := hF4 ha
        obtain ⟨j, hj⟩ := hb
        obtain ⟨i, hi⟩ := hne
        obtain ⟨c, hc⟩ := h
        omega
  refine ⟨?_, hodd⟩
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hna, hnb'⟩ := hno
  have ha : Odd a := Int.not_even_iff_odd.mp hna
  have hb : Even b := Int.not_odd_iff_even.mp hnb'
  have h := hF4 ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨i, hi⟩ := hodd
  obtain ⟨c, hc⟩ := h
  omega

private theorem p186_factor_necessary_main (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : IsABCarmichael a b n)
    (hcop : Nat.Coprime n b.natAbs) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hdvd : m₀ ∣ n) :
    Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
      ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1 := by
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := p186_forced a b n hn
  have hn0 : n ≠ 0 := by obtain ⟨h1, _⟩ := hn; omega
  refine ⟨(hF6 hcop).2.of_dvd_nat hdvd, Nat.Coprime.coprime_dvd_left hdvd hcop, ?_⟩
  intro ℓ hℓ
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have hℓm : ℓ ∣ m₀ := Nat.dvd_of_mem_primeFactors hℓ
  have hℓn : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓp, hℓm.trans hdvd, hn0⟩
  by_contra hne
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  have h1 : (r : ℤ) ∣ (ℓ : ℤ) - a := (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_left _ _)
  have h2 : (r : ℤ) ∣ b * m₀ := (Int.natCast_dvd_natCast.mpr hrd).trans (Int.gcd_dvd_right _ _)
  have hrint : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  rcases hrint.dvd_or_dvd h2 with hb' | hm'
  · have hrn : r ∣ n := hF1 ℓ hℓn r hr h1 hb'
    have hrb : r ∣ b.natAbs := Int.natCast_dvd.mp hb'
    exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hrn hrb)
  · have hrm : r ∣ m₀ := Int.natCast_dvd_natCast.mp hm'
    have hrn : r ∣ n := hrm.trans hdvd
    have hrb : (r : ℤ) ∣ b := hF3 ℓ hℓn r hr h1 hrn
    have hrb' : r ∣ b.natAbs := Int.natCast_dvd.mp hrb
    exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hrn hrb')

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_factor_necessary (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : ABCarmichael.IsABCarmichael a b n)
    (hcop : Nat.Coprime n b.natAbs) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (hdvd : m₀ ∣ n) :
    Odd m₀ ∧ Nat.Coprime m₀ b.natAbs ∧
      ∀ ℓ ∈ m₀.primeFactors, Int.gcd ((ℓ : ℤ) - a) (b * m₀) = 1 :=
  ABCarmichael.p186_factor_necessary_main a b ha hb n hn hcop m₀ hm₀ hdvd
