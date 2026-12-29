/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.order_two_classification`, Prove2Me theorem 9d00d467-18c8-5b47-b587-f7a6684420bd
  https://prove2.me/theorems/9d00d467-18c8-5b47-b587-f7a6684420bd
Submission 5cd4d65d-6bb7-4c15-9830-61ef172550f6 by vincentmele,
  submitted 2026-12-24 20:12 UTC, accepted 2026-12-24 20:13 UTC.
Statement by vincentmele, published 2026-12-24 16:53 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 20:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_order_two_classification`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_ShuniaWilliams_last_factor_of_two
import Theorems.Thm_ShuniaWilliams_howe_criterion_order_two
import Theorems.Thm_WilliamsVariants_type_patterns

namespace WilliamsVariants

/-- The residues of the powers of `p` modulo `p ^ 2 - 1`. -/
private lemma oc_mod (p i : ℕ) (hp : 2 ≤ p) : p ^ i % (p ^ 2 - 1) = 1 ∨ p ^ i % (p ^ 2 - 1) = p := by
  have hsq : p + 2 ≤ p ^ 2 := by nlinarith
  have hmod : p ^ 2 ≡ 1 [MOD p ^ 2 - 1] :=
    ((Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl).symm
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' i
  · left
    have h : p ^ (2 * a) ≡ 1 [MOD p ^ 2 - 1] := by
      rw [pow_mul p 2 a]
      have := hmod.pow a
      rwa [one_pow] at this
    have h' : p ^ (2 * a) % (p ^ 2 - 1) = 1 % (p ^ 2 - 1) := h
    rw [h']
    exact Nat.mod_eq_of_lt (by omega)
  · right
    have h : p ^ (2 * a + 1) ≡ p [MOD p ^ 2 - 1] := by
      rw [pow_succ p (2 * a), pow_mul p 2 a]
      have := (hmod.pow a).mul_right p
      rwa [one_pow, one_mul] at this
    have h' : p ^ (2 * a + 1) % (p ^ 2 - 1) = p % (p ^ 2 - 1) := h
    rw [h']
    exact Nat.mod_eq_of_lt (by omega)

private lemma oc_dvd_iff (x : ℤ) (hx : x ≠ 0) (e : ℕ) : (2 : ℤ) ^ e ∣ x ↔ e ≤ padicValInt 2 x := by
  have := padicValInt_dvd_iff (p := 2) e x
  simpa [hx] using this

/-- For a Williams number, `p ^ 2 - 1 ∣ n - p` is equivalent to the order-two congruences at `p`. -/
private lemma oc_prime (n p : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) (hpf : p ∈ n.primeFactors) :
    (∃ i : ℕ, n % (p ^ 2 - 1) = p ^ i % (p ^ 2 - 1)) ↔ (p ^ 2 - 1) ∣ (n - p) := by
  obtain ⟨hodd, hsq, h1n, hnp, hp⟩ := hn
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
  have hp2 := hpp.two_le
  have hple : p ≤ n := Nat.le_of_dvd (by omega) hpn
  have hsq2 : p + 2 ≤ p ^ 2 := by nlinarith
  obtain ⟨hA, hB⟩ := hp p hpf
  constructor
  · rintro ⟨i, hi⟩
    rcases oc_mod p i hp2 with h1 | h1
    · exfalso
      rw [h1] at hi
      have hmod : 1 ≡ n [MOD p ^ 2 - 1] := by
        have : n % (p ^ 2 - 1) = 1 % (p ^ 2 - 1) := by
          rw [hi, Nat.mod_eq_of_lt (by omega)]
        exact this.symm
      have h2 : p ^ 2 - 1 ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod
      have hdvm : p + 1 ∣ p ^ 2 - 1 := ⟨p - 1, by
        have h1p : 1 ≤ p ^ 2 := by omega
        have h1p' : 1 ≤ p := by omega
        zify [h1p, h1p']
        ring⟩
      have h3 : p + 1 ∣ n - 1 := dvd_trans hdvm h2
      have h4 := Nat.dvd_sub hB h3
      have h5 : n + 1 - (n - 1) = 2 := by omega
      rw [h5] at h4
      have := Nat.le_of_dvd (by norm_num) h4
      omega
    · have hmod : p ≡ n [MOD p ^ 2 - 1] := by
        have : n % (p ^ 2 - 1) = p % (p ^ 2 - 1) := by
          rw [hi, h1, Nat.mod_eq_of_lt (by omega)]
        exact this.symm
      exact (Nat.modEq_iff_dvd' hple).mp hmod
  · intro h
    refine ⟨1, ?_⟩
    have hmod : p ≡ n [MOD p ^ 2 - 1] := (Nat.modEq_iff_dvd' hple).mpr h
    rw [pow_one]
    exact hmod.symm

end WilliamsVariants

open WilliamsVariants in
theorem _root_.P2MRelease.sol_WilliamsVariants_order_two_classification (n : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) :
    (ShuniaWilliams.IsCarmichaelOfOrder 2 n ↔ ∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p)) ∧
    (Even n.primeFactors.card → ¬ ShuniaWilliams.IsCarmichaelOfOrder 2 n) ∧
    (n % 8 = 3 ∨ n % 8 = 5 → ShuniaWilliams.IsCarmichaelOfOrder 2 n) := by
  have hn' := hn
  obtain ⟨hodd, hsq, h1n, hnp, hp⟩ := hn'
  have hcar : ShuniaWilliams.IsCarmichaelOfOrder 2 n ↔ ∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p) := by
    rw [ShuniaWilliams.howe_criterion_order_two n h1n hnp]
    constructor
    · rintro ⟨-, h⟩ p hpf
      obtain ⟨i, hi⟩ := h p hpf 2 (by norm_num) le_rfl
      exact (oc_prime n p hn hpf).mp ⟨i, hi⟩
    · intro h
      refine ⟨hsq, fun p hpf r hr1 hr2 => ?_⟩
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
      have hp2 := hpp.two_le
      obtain ⟨hA, -⟩ := hp p hpf
      interval_cases r
      · refine ⟨0, ?_⟩
        have hmod : 1 ≡ n [MOD p - 1] := (Nat.modEq_iff_dvd' (by omega)).mpr hA
        rw [pow_one, pow_zero]
        exact hmod.symm
      · exact (oc_prime n p hn hpf).mpr (h p hpf)
  have hA := (ShuniaWilliams.last_factor_of_two n hn).1
  have hiff : ∀ p ∈ n.primeFactors, ((p ^ 2 - 1) ∣ (n - p) ↔ lev n p = lev n n) :=
    fun p hpf => (hA p hpf).1.trans (hA p hpf).2
  have hM6 := type_patterns n hn
  refine ⟨hcar, ?_, ?_⟩
  · intro hev hC
    have hS := hcar.mp hC
    have hlevs : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, lev n p = lev n q := fun p hpf q hq =>
      ((hiff p hpf).mp (hS p hpf)).trans ((hiff q hq).mp (hS q hq)).symm
    have := (hM6.2.2.1 hlevs).1.mp hS
    exact (Nat.not_even_iff_odd.mpr this) hev
  · intro h8
    have hsgn : (sgn4 n = 1 ∧ n % 4 = 1) ∨ (sgn4 n = -1 ∧ n % 4 = 3) := by
      rcases h8 with h | h
      · right; exact ⟨by simp [sgn4]; omega, by omega⟩
      · left; exact ⟨by simp [sgn4]; omega, by omega⟩
    have hx : (n : ℤ) - sgn4 n ≠ 0 := by
      rcases hsgn with ⟨h, h4'⟩ | ⟨h, h4'⟩ <;> rw [h] <;> omega
    have hf : lev n n = 2 := by
      have h4 : (2 : ℤ) ^ 2 ∣ (n : ℤ) - sgn4 n := by
        rw [show (2 : ℤ) ^ 2 = 4 by norm_num]
        rcases hsgn with ⟨h, h4'⟩ | ⟨h, h4'⟩ <;> rw [h] <;> omega
      have h8' : ¬ (2 : ℤ) ^ 3 ∣ (n : ℤ) - sgn4 n := by
        rw [show (2 : ℤ) ^ 3 = 8 by norm_num]
        rcases hsgn with ⟨h, h4'⟩ | ⟨h, h4'⟩ <;> rw [h] <;> omega
      have e1 := (oc_dvd_iff _ hx 2).mp h4
      have e2 : ¬ 3 ≤ padicValInt 2 ((n : ℤ) - sgn4 n) := fun h3 => h8' ((oc_dvd_iff _ hx 3).mpr h3)
      show padicValInt 2 ((n : ℤ) - sgn4 n) = 2
      omega
    apply hcar.mpr
    intro p hpf
    have := hM6.1 p hpf
    exact (hiff p hpf).mpr (by omega)
