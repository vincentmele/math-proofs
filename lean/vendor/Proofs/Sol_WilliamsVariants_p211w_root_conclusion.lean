/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.p211w_root_conclusion`, Prove2Me theorem a7676714-f90c-59aa-a93c-bc23c644580f
  https://prove2.me/theorems/a7676714-f90c-59aa-a93c-bc23c644580f
Submission 2f4603eb-9000-476d-a5c7-865f2706118d by vincentmele,
  submitted 2026-12-24 19:30 UTC, accepted 2026-12-24 19:31 UTC.
Statement by vincentmele, published 2026-12-24 19:30 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_p211w_root_conclusion`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams

/-!
# A Williams number with one root prime of class 23 (mod 24), from its residues

`n` squarefree, `p₀ ∣ n` prime with `p₀ ≡ 23 (mod 24)`, `n ≠ p₀`, `n ≡ p₀ (mod p₀² - 1)`, and every other
prime factor `p` has `p ≡ 11 (mod 24)` and `(p² - 1)/2 ∣ n - p`. Since `24 ∣ p₀² - 1`, `n ≡ 23 (mod 24)`;
the Williams conditions follow from `p ∓ 1 ∣ (p² - 1)/2` at `p ≠ p₀` and `p₀ ∓ 1 ∣ p₀² - 1`; type T at
`p ≠ p₀` because `n ≡ 7` and `p ≡ 3 (mod 8)` while `8 ∣ p² - 1`; and `ω(n)` is odd because
`7 ≡ 7 · 3^k (mod 8)` forces `k` even. (The variant of Theorem 1.1 of J. M. Shunia, *Infinitely many
Williams numbers*, with the root in the class 23 mod 24.)
-/

namespace WilliamsVariants.P211wConclusion

private lemma succ_dvd_sq_sub_one (a : ℕ) : a + 1 ∣ a ^ 2 - 1 := by
  rcases a with _ | b
  · simp
  · refine ⟨b, ?_⟩
    have h : (b + 1) ^ 2 = (b + 1 + 1) * b + 1 := by ring
    omega

private lemma half_sq_sub_one (k : ℕ) : ((2 * k + 1) ^ 2 - 1) / 2 = 2 * k * (k + 1) := by
  have h : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k * (k + 1)) := by
    have : (2 * k + 1) ^ 2 = 2 * (2 * k * (k + 1)) + 1 := by ring
    omega
  rw [h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

private lemma prod_mod_eight : ∀ S : Finset ℕ, (∀ p ∈ S, p % 8 = 3) →
    (∏ p ∈ S, p) % 8 = if Even S.card then 1 else 3 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.mul_mod,
      h a (Finset.mem_insert_self a s), ih (fun p hp => h p (Finset.mem_insert_of_mem hp))]
    by_cases he : Even s.card <;> simp [he, Nat.even_add_one]

end WilliamsVariants.P211wConclusion

open WilliamsVariants.P211wConclusion in
theorem _root_.P2MRelease.sol_WilliamsVariants_p211w_root_conclusion (n p₀ : ℕ) (hsq : Squarefree n) (hp₀ : p₀.Prime) (hp₀n : p₀ ∣ n)
    (hp₀mod : p₀ % 24 = 23) (hne : n ≠ p₀) (hM : n ≡ p₀ [MOD p₀ ^ 2 - 1])
    (hrest : ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ (p ^ 2 - 1) / 2 ∣ n - p) :
    ShuniaWilliams.IsWilliamsNumber n ∧ n % 24 = 23 ∧ Odd n.primeFactors.card ∧
      ∃ p₁ ∈ n.primeFactors, p₁ % 24 = 23 ∧ (p₁ ^ 2 - 1) ∣ (n - p₁) ∧
        ∀ p ∈ n.primeFactors, p ≠ p₁ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p) := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hp₀2 : 2 ≤ p₀ := hp₀.two_le
  have hp₀le : p₀ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hp₀n
  have hp₀mem : p₀ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀, hp₀n, hn0⟩
  -- residues of `n` modulo 24 and 8
  have hsq24 : p₀ ^ 2 % 24 = 1 := by rw [Nat.pow_mod, hp₀mod] <;> norm_num
  have h24 : 24 ∣ p₀ ^ 2 - 1 := by omega
  have hn24 : n % 24 = p₀ % 24 := Nat.ModEq.of_dvd h24 hM
  have hn24' : n % 24 = 23 := by omega
  have hn8 : n % 8 = 7 := by omega
  have hp₀8 : p₀ % 8 = 7 := by omega
  -- type S at the root
  have hS0 : (p₀ ^ 2 - 1) ∣ n - p₀ := (Nat.modEq_iff_dvd' hp₀le).mp hM.symm
  -- type T at the other primes
  have hT : ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p) := by
    intro p hp hpp
    have hp11 := (hrest p hp hpp).1
    refine ⟨hp11, fun hdvd => ?_⟩
    have hple : p ≤ n := Nat.le_of_mem_primeFactors hp
    have hp8 : p % 8 = 3 := by omega
    have hpsq8 : p ^ 2 % 8 = 1 := by rw [Nat.pow_mod, hp8] <;> norm_num
    have h8 : 8 ∣ p ^ 2 - 1 := by omega
    have h8' : 8 ∣ n - p := h8.trans hdvd
    omega
  -- the Williams conditions
  have hW : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ (p + 1) ∣ (n + 1) := by
    intro p hp
    have hple : p ≤ n := Nat.le_of_mem_primeFactors hp
    by_cases hpp : p = p₀
    · rw [hpp]
      refine ⟨?_, ?_⟩
      · have h1 : p₀ - 1 ∣ n - p₀ := (Nat.sub_one_dvd_pow_sub_one p₀ 2).trans hS0
        have h2 : n - 1 = (n - p₀) + (p₀ - 1) := by omega
        rw [h2]; exact dvd_add h1 dvd_rfl
      · have h1 : p₀ + 1 ∣ n - p₀ := (succ_dvd_sq_sub_one p₀).trans hS0
        have h2 : n + 1 = (n - p₀) + (p₀ + 1) := by omega
        rw [h2]; exact dvd_add h1 dvd_rfl
    · obtain ⟨hp11, hhalf⟩ := hrest p hp hpp
      obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
      have hhk : (p ^ 2 - 1) / 2 = 2 * k * (k + 1) := by rw [hk]; exact half_sq_sub_one k
      rw [hhk] at hhalf
      refine ⟨?_, ?_⟩
      · have h1 : p - 1 ∣ n - p := by
          have h3 : p - 1 = 2 * k := by omega
          rw [h3]; exact (Dvd.intro _ rfl).trans hhalf
        have h2 : n - 1 = (n - p) + (p - 1) := by omega
        rw [h2]; exact dvd_add h1 dvd_rfl
      · have h1 : p + 1 ∣ n - p := by
          have h3 : 2 * k * (k + 1) = (p + 1) * k := by rw [hk]; ring
          rw [h3] at hhalf; exact (Dvd.intro _ rfl).trans hhalf
        have h2 : n + 1 = (n - p) + (p + 1) := by omega
        rw [h2]; exact dvd_add h1 dvd_rfl
  -- composite
  have hnp : ¬ n.Prime := fun h =>
    hne ((h.eq_one_or_self_of_dvd p₀ hp₀n).resolve_left (by omega)).symm
  -- an odd number of prime factors
  have hS : ∀ p ∈ n.primeFactors.erase p₀, p % 8 = 3 := by
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have := (hrest p hp'.2 hp'.1).1
    omega
  have hprod : p₀ * ∏ p ∈ n.primeFactors.erase p₀, p = n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => p) hp₀mem]
    exact Nat.prod_primeFactors_of_squarefree hsq
  have hmod := prod_mod_eight _ hS
  have heven : Even (n.primeFactors.erase p₀).card := by
    by_contra hodd
    rw [if_neg hodd] at hmod
    have h5 : n % 8 = 5 := by rw [← hprod, Nat.mul_mod, hmod, hp₀8] <;> norm_num
    omega
  have hcard : (n.primeFactors.erase p₀).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one hp₀mem
  have hωodd : Odd n.primeFactors.card := by
    rw [← hcard]; exact heven.add_one
  exact ⟨⟨Nat.odd_iff.mpr (by omega), hsq, by omega, hnp, hW⟩, hn24', hωodd,
    p₀, hp₀mem, hp₀mod, hS0, hT⟩
