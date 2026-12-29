/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.supply_korselt_modulus`, Prove2Me theorem 385130a7-4aa2-54b4-8ca2-b3c279b9f72a
  https://prove2.me/theorems/385130a7-4aa2-54b4-8ca2-b3c279b9f72a
Submission 9b08f3fd-733e-4ff5-af8f-c9cbb73eda88 by vincentmele,
  submitted 2026-12-27 02:04 UTC, accepted 2026-12-27 02:06 UTC.
Statement by vincentmele, published 2026-12-26 21:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:06 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_supply_korselt_modulus`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_GP2aLowerHalf_divisors_of_modulus

namespace GP2aLowerHalf

private theorem p244b_part1 (Y T : ℝ) (hY : 1 < Y) (hT : 1 < T) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y)
    (L' : ℕ) (hL' : 1 ≤ L') (hdvd : ∀ p ∈ P, (p - 1) ∣ L')
    (n : ℕ) (hn : 1 < n) (hnT : (n : ℝ) ≤ T) (hmod : n ≡ 1 [MOD L']) :
    (L' : ℝ) < T ∧ P.card ≤ (L'.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card := by
  constructor
  · have h1 : L' ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hmod.symm
    have h2 : L' ≤ n - 1 := Nat.le_of_dvd (by omega) h1
    have h3 : L' < n := by omega
    exact lt_of_lt_of_le (by exact_mod_cast h3) hnT
  · refine Finset.card_le_card_of_injOn (fun p => p - 1) ?_ ?_
    · intro p hp
      have hpp := hP p hp
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hdvd p hp, by omega⟩, ?_⟩
      have h1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      exact h1.trans hpp.2.2
    · intro p hp q hq hpq
      have hp2 := (hP p hp).1.two_le
      have hq2 := (hP q hq).1.two_le
      simp only at hpq
      omega

private theorem p244b_part2 (A ε : ℝ) (hA : 1 < A) (hε : 0 < ε) :
    ∃ Y₁ : ℝ, ∀ Y T : ℝ, 1 < Y → 1 < T → Y₁ ≤ Y →
      Real.log T ≤ Real.log Y ^ A →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) →
      ∀ L' : ℕ, 1 ≤ L' → (∀ p ∈ P, (p - 1) ∣ L') →
        (∃ n : ℕ, 1 < n ∧ (n : ℝ) ≤ T ∧ n ≡ 1 [MOD L']) →
          (P.card : ℝ) ≤ Y ^ (1 - 1 / A + ε) := by
  obtain ⟨Y₁, hY₁⟩ := divisors_of_modulus A 1 ε hA le_rfl hε
  refine ⟨Y₁, fun Y T hY hT hY₁Y hlogT P hP L' hL' hdvd ⟨n, hn, hnT, hmod⟩ => ?_⟩
  obtain ⟨hLT, hcard⟩ := p244b_part1 Y T hY hT P hP L' hL' hdvd n hn hnT hmod
  have hlogL : Real.log (L' : ℝ) ≤ 1 * Real.log Y ^ A := by
    have : Real.log (L' : ℝ) ≤ Real.log T :=
      Real.log_le_log (by exact_mod_cast hL') hLT.le
    linarith
  have h2 := hY₁ Y hY₁Y L' hL' hlogL
  calc (P.card : ℝ) ≤ ((L'.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ Y ^ (1 - 1 / A + ε) := h2

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_supply_korselt_modulus :
    (∀ Y T : ℝ, 1 < Y → 1 < T → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) →
      ∀ L' : ℕ, 1 ≤ L' → (∀ p ∈ P, (p - 1) ∣ L') →
        ∀ n : ℕ, 1 < n → (n : ℝ) ≤ T → n ≡ 1 [MOD L'] →
          (L' : ℝ) < T ∧ P.card ≤ (L'.divisors.filter fun d : ℕ => (d : ℝ) ≤ Y).card) ∧
    (∀ A ε : ℝ, 1 < A → 0 < ε → ∃ Y₁ : ℝ, ∀ Y T : ℝ, 1 < Y → 1 < T → Y₁ ≤ Y →
      Real.log T ≤ Real.log Y ^ A →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y) →
      ∀ L' : ℕ, 1 ≤ L' → (∀ p ∈ P, (p - 1) ∣ L') →
        (∃ n : ℕ, 1 < n ∧ (n : ℝ) ≤ T ∧ n ≡ 1 [MOD L']) →
          (P.card : ℝ) ≤ Y ^ (1 - 1 / A + ε)) :=
  ⟨fun Y T hY hT P hP L' hL' hdvd n hn hnT hmod =>
      p244b_part1 Y T hY hT P hP L' hL' hdvd n hn hnT hmod,
    p244b_part2⟩
