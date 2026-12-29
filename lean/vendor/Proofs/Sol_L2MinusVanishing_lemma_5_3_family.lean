/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_5_3_family`, Prove2Me theorem 395de0d3-2670-5011-80dd-58ab5f7e22af
  https://prove2.me/theorems/395de0d3-2670-5011-80dd-58ab5f7e22af
Submission 39e77049-9ebb-460e-8b93-6c77d51e2e12 by vincentmele,
  submitted 2026-12-27 02:29 UTC, accepted 2026-12-27 02:30 UTC.
Statement by vincentmele, published 2026-12-26 20:45 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_5_3_family`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_2_2_expansion
import Theorems.Thm_L2MinusVanishing_lemma_2_3_local_factors
import Theorems.Thm_L2MinusVanishing_thm_2_4_criterion

open L2MinusVanishing

namespace P245BFam

private lemma two_pow_dvd_iff {m : ℕ} (hm : m ≠ 0) (k : ℕ) : 2 ^ k ∣ m ↔ k ≤ padicValNat 2 m :=
  padicValNat_dvd_iff_le hm

private lemma pv_two {x : ℕ} (hx : x ≠ 0) (h : x % 8 = 4) : padicValNat 2 x = 2 := by
  have h1 := (two_pow_dvd_iff hx 2).1 (show 4 ∣ x by omega)
  have h2 : ¬ 3 ≤ padicValNat 2 x := fun h' => by
    have := (two_pow_dvd_iff hx 3).2 h'
    have h4 : 8 ∣ x := this
    omega
  omega

private lemma qk_prop {k ℓ : ℕ} (h : ℓ ∈ Qk k) : ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ≠ 61 := by
  have hinf : {ℓ : ℕ | ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ≠ 61}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (a + 62)
    exact ⟨q, ⟨hq2, by omega, by omega⟩, by omega⟩
  unfold Qk at h
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  exact Nat.nth_mem_of_infinite hinf i

private lemma five_mem {k : ℕ} (hk : 1 ≤ k) : 5 ∈ Qk k := by
  have h5 : (fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ≠ 61) 5 := ⟨by norm_num, le_rfl, by decide⟩
  have hc : Nat.count (fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ≠ 61) 5 = 0 := by decide
  have h0 : Nat.nth (fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ≠ 61) 0 = 5 := by
    simpa [hc] using Nat.nth_count (p := fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ≠ 61) h5
  unfold Qk
  exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), h0⟩

private lemma dvd_of_mod_eq {ℓ N r : ℕ} (hℓ : 0 < ℓ) (h : N % ℓ = r) : ℓ ∣ N - r := by
  refine ⟨N / ℓ, ?_⟩
  have := Nat.div_add_mod N ℓ
  omega

private lemma dvd_succ_of_mod {ℓ N : ℕ} (hℓ : 0 < ℓ) (h : N % ℓ = ℓ - 1) : ℓ ∣ N + 1 := by
  have h1 := Nat.div_add_mod N ℓ
  refine ⟨N / ℓ + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

end P245BFam

open P245BFam in
theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_5_3_family (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm : m ∈ Nk k) (hm1 : 1 < m)
    (ha : InAk k (61 * m)) :
    (1 < 61 * m ∧ ¬ (61 * m).Prime) ∧ (61 * m) % 12 = 1 ∧ L2minus (61 * m) ≠ 0 := by
  obtain ⟨ha24, haℓ⟩ := ha
  obtain ⟨hm0, hmP⟩ := hm
  have hcomp : ¬ (61 * m).Prime := Nat.not_prime_mul (by norm_num) (by omega)
  have hN : IsOddComposite (61 * m) := ⟨Nat.odd_iff.2 (by omega), by omega, hcomp⟩
  refine ⟨⟨by omega, hcomp⟩, by omega, ?_⟩
  set N := 61 * m with hNdef
  have hne : N - 1 ≠ 0 := by omega
  have hs : sval N = 2 := pv_two hne (by omega)
  have hl : ∀ ℓ ∈ Qk k, ℓ ∣ N + 1 := by
    intro ℓ hℓ
    obtain ⟨hp, h5, -⟩ := qk_prop hℓ
    exact dvd_succ_of_mod (by omega) (haℓ ℓ hℓ)
  have h61m : ¬ 61 ∣ m := by
    intro h
    have : 61 ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨by norm_num, h, by omega⟩
    exact (hmP 61 this).2.2.1 rfl
  have h61f : 61 ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨by norm_num, ⟨m, rfl⟩, by omega⟩
  have h61O : 61 ∈ Opart N := by
    refine Finset.mem_filter.2 ⟨h61f, ?_⟩
    have : N.factorization 61 = 1 := by
      rw [hNdef, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd h61m]
      simp [Nat.Prime.factorization_self (by norm_num : Nat.Prime 61)]
    rw [this]; exact odd_one
  obtain ⟨-, hb⟩ := lemma_2_2_expansion N hN
  have hloc61 := lemma_2_3_local_factors N 61 hN (by norm_num) ⟨m, rfl⟩
  have hv61 : 0 < vP N 61 := hloc61.2.2 (Or.inl (by
    rw [hs]; exact pv_two (by norm_num) (by norm_num)))
  have hu61 : 0 < uP N 61 := hloc61.1.2 (Or.inr ⟨5, by norm_num, ⟨2, rfl⟩,
    Nat.dvd_gcd (hl 5 (five_mem hk)) (by norm_num)⟩)
  rw [thm_2_4_criterion N hN]
  refine ⟨fun p hp => ?_, Or.inl ⟨61, h61O, hu61, hv61⟩⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hnn := hb p hp
  have hloc := lemma_2_3_local_factors N p hN hpp hpN
  rcases (Nat.Prime.dvd_mul hpp).1 hpN with h61 | hpm
  · have : p = 61 := (Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).1 h61
    subst this; omega
  · have hpP := hmP p (Nat.mem_primeFactors.2 ⟨hpp, hpm, by omega⟩)
    obtain ⟨-, -, -, -, hcase⟩ := hpP
    have hp2 := hpp.two_le
    have hpe : p - 1 ≠ 0 := by omega
    rcases hcase with h4 | ⟨ℓ, hℓ, hmod⟩
    · have h2 : 2 ≤ padicValNat 2 (p - 1) := (two_pow_dvd_iff hpe 2).1 (show 4 ∣ p - 1 by omega)
      rcases lt_or_eq_of_le h2 with hlt | heq
      · have : 0 < uP N p := hloc.1.2 (Or.inl (by rw [hs]; exact hlt))
        omega
      · have : 0 < vP N p := hloc.2.2 (Or.inl (by rw [hs]; exact heq.symm))
        omega
    · obtain ⟨hℓp, hℓ5, -⟩ := qk_prop hℓ
      have hodd : Odd ℓ := hℓp.odd_of_ne_two (by omega)
      have hd1 := hl ℓ hℓ
      rcases hmod with h1 | h1
      · have hd2 : ℓ ∣ p - 1 := dvd_of_mod_eq (by omega) h1
        have : 0 < uP N p := hloc.1.2 (Or.inr ⟨ℓ, hℓp, hodd, Nat.dvd_gcd hd1 hd2⟩)
        omega
      · have hd2 : ℓ ∣ p + 1 := dvd_succ_of_mod (by omega) h1
        have : 0 < vP N p := hloc.2.2 (Or.inr ⟨ℓ, hℓp, hodd, Nat.dvd_gcd hd1 hd2⟩)
        omega
