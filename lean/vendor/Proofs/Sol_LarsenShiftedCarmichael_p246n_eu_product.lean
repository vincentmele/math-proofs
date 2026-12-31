/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246n_eu_product`, Prove2Me theorem 4c9db894-9df7-5669-a626-4bdfb85a396d
  https://prove2.me/theorems/4c9db894-9df7-5669-a626-4bdfb85a396d
Submission d20ce9fa-d140-4292-ad1b-6e0b1222ee01 by vincentmele,
  submitted 2026-12-30 05:27 UTC, accepted 2026-12-30 05:29 UTC.
Statement by vincentmele, published 2026-12-30 05:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 05:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_product`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-! Euler-product inequality: for a nonnegative multiplicative `g`,
`Σ_{1 ≤ e ≤ N} g(e) ≤ ∏_{p ≤ N prime} Σ_{k ≤ N} g(p^k)`. -/

namespace LarsenShiftedCarmichael.P246nEU

open Finset

private lemma ep_prod_pow (g : ℕ → ℝ) (hg1 : g 1 = 1) (hmul : ∀ m n, m.Coprime n → g (m * n) = g m * g n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k : ℕ → ℕ) :
    g (∏ p ∈ S, p ^ k p) = ∏ p ∈ S, g (p ^ k p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hg1]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [hmul _ _ ?_, ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))]
    apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (hS a (Finset.mem_insert_self a S)) (hS p (Finset.mem_insert_of_mem hp))).mpr
      (fun h => ha (h ▸ hp))

end LarsenShiftedCarmichael.P246nEU

open LarsenShiftedCarmichael.P246nEU in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_product (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg1 : g 1 = 1)
    (hmul : ∀ m n, m.Coprime n → g (m * n) = g m * g n) (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, g e ≤
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ∑ k ∈ Finset.range (N + 1), g (p ^ k) := by
  classical
  obtain ⟨PS, hPS⟩ : ∃ PS : Finset ℕ, PS = (Finset.range (N + 1)).filter Nat.Prime := ⟨_, rfl⟩
  rw [← hPS, Finset.prod_sum]
  have hmemPS : ∀ p, p ∈ PS ↔ p ≤ N ∧ p.Prime := by
    intro p
    rw [hPS, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  let φ : ℕ → (∀ p ∈ PS, ℕ) := fun e p _ => e.factorization p
  have hφmem : ∀ e ∈ Finset.Icc 1 N, φ e ∈ PS.pi (fun _ => Finset.range (N + 1)) := by
    intro e he
    rw [Finset.mem_Icc] at he
    rw [Finset.mem_pi]
    intro p _
    rw [Finset.mem_range]
    show e.factorization p < N + 1
    have := Nat.factorization_lt p (show e ≠ 0 by omega)
    omega
  have hφinj : Set.InjOn φ (Finset.Icc 1 N : Set ℕ) := by
    intro e he e' he' h
    simp only [Finset.coe_Icc, Set.mem_Icc] at he he'
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hp : p ∈ PS
    · exact congrFun (congrFun h p) hp
    · rw [hmemPS] at hp
      by_cases hpp : p.Prime
      · have hpN : N < p := by
          by_contra hc
          exact hp ⟨by omega, hpp⟩
        rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => by
              have := Nat.le_of_dvd (by omega) hd; omega),
            Nat.factorization_eq_zero_of_not_dvd (fun hd => by
              have := Nat.le_of_dvd (by omega) hd; omega)]
      · rw [Nat.factorization_eq_zero_of_not_prime e hpp, Nat.factorization_eq_zero_of_not_prime e' hpp]
  have hval : ∀ e ∈ Finset.Icc 1 N, g e = ∏ p ∈ PS.attach, g (p.1 ^ φ e p.1 p.2) := by
    intro e he
    rw [Finset.mem_Icc] at he
    rw [Finset.prod_attach PS (fun p => g (p ^ e.factorization p))]
    rw [← ep_prod_pow g hg1 hmul PS (fun p hp => ((hmemPS p).mp hp).2) (fun p => e.factorization p)]
    congr 1
    have hsub : e.primeFactors ⊆ PS := by
      intro p hp
      rw [hmemPS]
      exact ⟨le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) he.2,
        Nat.prime_of_mem_primeFactors hp⟩
    rw [← Finset.prod_subset hsub (fun p _ hp => by
      rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hp (Nat.mem_primeFactors.mpr
        ⟨((hmemPS p).mp ‹_›).2, hd, by omega⟩)), pow_zero])]
    exact (Nat.prod_factorization_pow_eq_self (show e ≠ 0 by omega)).symm
  calc ∑ e ∈ Finset.Icc 1 N, g e = ∑ e ∈ Finset.Icc 1 N, ∏ p ∈ PS.attach, g (p.1 ^ φ e p.1 p.2) :=
        Finset.sum_congr rfl hval
    _ = ∑ κ ∈ (Finset.Icc 1 N).image φ, ∏ p ∈ PS.attach, g (p.1 ^ κ p.1 p.2) :=
        (Finset.sum_image (f := fun κ => ∏ p ∈ PS.attach, g (p.1 ^ κ p.1 p.2)) hφinj).symm
    _ ≤ ∑ κ ∈ PS.pi (fun _ => Finset.range (N + 1)), ∏ p ∈ PS.attach, g (p.1 ^ κ p.1 p.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro κ hκ
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hκ
          exact hφmem e he
        · intro κ _ _
          exact Finset.prod_nonneg fun p _ => hg0 _
