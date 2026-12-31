/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246c_pair_data`, Prove2Me theorem 3377e8b2-394d-53c2-8439-5eabb62dcd06
  https://prove2.me/theorems/3377e8b2-394d-53c2-8439-5eabb62dcd06
Submission ed51e525-d4dd-4da4-91ac-6316ed7660e1 by vincentmele,
  submitted 2026-12-28 01:28 UTC, accepted 2026-12-28 01:31 UTC.
Statement by vincentmele, published 2026-12-28 01:09 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-28 01:31 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_data`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246c_shift_data

open LarsenShiftedCarmichael

private lemma p246c_rpow_le_self (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ ((1 : ℝ) / 100) ≤ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (n : ℝ) ^ ((1 : ℝ) / 100) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = n := Real.rpow_one _

private lemma p246c_coprime_of_eq (a : ℤ) (ha : a = 1 ∨ a = -1) (p q : ℕ) (h : (p : ℤ) = 2 * (q : ℤ) + a) :
    Nat.Coprime q p := by
  rw [← Nat.isCoprime_iff_coprime]
  refine ⟨-2 * a, a, ?_⟩
  rw [h]
  rcases ha with rfl | rfl <;> ring

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246c_pair_data (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b ≠ 0) (T n₂ n₃ : ℕ)
    (hn₂ : 2 ^ 100 < n₂) (hbn : (b.natAbs : ℝ) < (n₂ : ℝ) ^ ((1 : ℝ) / 100))
    (hn₃ : (2 * n₂ : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100)) (p₂ p₃ : ℕ)
    (hp₂ : p₂ ∈ P2set a T n₂) (hp₃ : p₃ ∈ P3set a b T n₂ n₃) :
    p₂.Prime ∧ p₃.Prime ∧ p₂ < p₃ ∧ 3 ≤ p₂ ∧ b.natAbs < p₂ ∧
      (p₂ : ℤ) = 2 * (halfShift a p₂ : ℤ) + a ∧ (p₃ : ℤ) = 2 * (halfShift a p₃ : ℤ) + a ∧
      Odd (halfShift a p₂) ∧ Odd (halfShift a p₃) ∧ halfShift a p₂ < p₃ ∧
      (∀ ℓ ∈ (halfShift a p₂).primeFactors, b.natAbs < ℓ) ∧ (∀ ℓ ∈ (halfShift a p₃).primeFactors, p₂ < ℓ) ∧
      Nat.Coprime (halfShift a p₂) p₂ ∧ Nat.Coprime (halfShift a p₃) p₃ := by
  simp only [P2set, Finset.mem_filter, Finset.mem_Ico] at hp₂
  simp only [P3set, Finset.mem_filter, Finset.mem_Ico] at hp₃
  obtain ⟨⟨hn2a, hn2b⟩, hpr2, hT2, hm2⟩ := hp₂
  obtain ⟨⟨hn3a, hn3b⟩, hpr3, hT3, hm3, -⟩ := hp₃
  have h2pow : (2 : ℝ) ^ 100 < n₂ := by exact_mod_cast hn₂
  have hn₂R : (1 : ℝ) ≤ n₂ := by
    have : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num)
    linarith
  have hr3 : ((n₃ : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 = n₃ := by
    have := Real.rpow_inv_natCast_pow (x := (n₃ : ℝ)) (n := 100) (Nat.cast_nonneg n₃) (by norm_num)
    simpa [one_div] using this
  have hr3pos : (0 : ℝ) ≤ (n₃ : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg (Nat.cast_nonneg n₃) _
  have hn3big : 2 ^ 100 < n₃ := by
    have h2 : (2 : ℝ) < (n₃ : ℝ) ^ ((1 : ℝ) / 100) := by
      have : (1 : ℝ) ≤ 2 ^ 100 := one_le_pow₀ (by norm_num)
      linarith
    have h3 : (2 : ℝ) ^ 100 < ((n₃ : ℝ) ^ ((1 : ℝ) / 100)) ^ 100 :=
      pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
    rw [hr3] at h3
    exact_mod_cast h3
  obtain ⟨e2, hodd2, hq2odd, hq2le, hf2, -⟩ :=
    p246c_shift_data a ha T n₂ p₂ hn₂ hpr2 hn2a hn2b hT2 hm2
  obtain ⟨e3, hodd3, hq3odd, hq3le, hf3, -⟩ :=
    p246c_shift_data a ha T n₃ p₃ hn3big hpr3 hn3a hn3b hT3 hm3
  have hp2R : (p₂ : ℝ) < 2 * n₂ := by exact_mod_cast hn2b
  have hrle : (n₃ : ℝ) ^ ((1 : ℝ) / 100) ≤ n₃ := p246c_rpow_le_self n₃ (by omega)
  have hn3R : (n₃ : ℝ) ≤ p₃ := by exact_mod_cast hn3a
  have hp23 : p₂ < p₃ := by
    have : (p₂ : ℝ) < p₃ := by linarith
    exact_mod_cast this
  have hbp : b.natAbs < p₂ := by
    have h1 : (b.natAbs : ℝ) < n₂ := lt_of_lt_of_le hbn (p246c_rpow_le_self n₂ (by omega))
    have h2 : (n₂ : ℝ) ≤ p₂ := by exact_mod_cast hn2a
    exact_mod_cast lt_of_lt_of_le h1 h2
  refine ⟨hpr2, hpr3, hp23, by omega, hbp, e2, e3, hq2odd, hq3odd, by omega, ?_, ?_,
    p246c_coprime_of_eq a ha _ _ e2, p246c_coprime_of_eq a ha _ _ e3⟩
  · intro ℓ hℓ
    have := hf2 ℓ hℓ
    have : (b.natAbs : ℝ) < ℓ := lt_of_lt_of_le hbn this
    exact_mod_cast this
  · intro ℓ hℓ
    have := hf3 ℓ hℓ
    have : (p₂ : ℝ) < ℓ := by linarith
    exact_mod_cast this
