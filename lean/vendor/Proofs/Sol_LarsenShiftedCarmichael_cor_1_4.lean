/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.cor_1_4`, Prove2Me theorem 987af389-de1e-50d1-a61e-e6b5d55a3908
  https://prove2.me/theorems/987af389-de1e-50d1-a61e-e6b5d55a3908
Submission dc91c7eb-05be-4d94-82cf-fd739587a426 by vincentmele,
  submitted 2026-12-28 01:43 UTC, accepted 2026-12-30 11:02 UTC.
Statement by vincentmele, published 2026-12-26 21:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 11:02 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_4`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_thm_1_3
import Theorems.Thm_LarsenShiftedCarmichael_prop_5_2_table
import Theorems.Thm_ABCarmichael_classification

open LarsenShiftedCarmichael

private theorem p246b_adm_one (a b : ℤ) (hb : Odd b) (hE : ¬ InE b) : AdmissibleMultiplier a b 1 := by
  have h1 : multModulus a 1 = 1 := by simp [multModulus, lambdaA]
  refine ⟨one_pos, squarefree_one, odd_one, by simp, ?_, ?_, ?_⟩
  · rw [h1]; simp
  · rw [h1]
    rw [Subsingleton.elim ((b : ZMod 1) * (((1 : ℕ) : ZMod 1))⁻¹) 1]
    simp
  · simpa using hE

private theorem p246b_odd_of_inE (b : ℤ) (hE : InE b) : Odd b := by
  obtain ⟨s, hs, h | h⟩ := hE
  · rw [h]; exact (hs.pow).neg
  · rw [h]; exact (Odd.mul ⟨-2, by norm_num⟩ hs.pow)

private theorem p246b_cp_le (a b m : ℤ) (x : ℝ) :
    ABCarmichael.countPrimeTo a b m x ≤ ABCarmichael.count a b x := by
  unfold ABCarmichael.countPrimeTo ABCarmichael.count
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ ?_)
  · rintro n ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · exact (Set.finite_Iic ⌊x⌋₊).subset fun n hn => Nat.le_floor hn.2

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_cor_1_4 :
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → Odd b → ¬ InE b →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x) ∧
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → |b| ≤ 1000 →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.count 1 (-1) x ∧
        x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.count (-1) (-1) x) ∧
    (∀ a b : ℤ, (a = 1 ∨ a = -1) → (|b| ≤ 1000 ∨ ¬ InE b) →
      ({n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs}.Infinite ↔ Odd b)) := by
  have hA : ∀ a b : ℤ, (a = 1 ∨ a = -1) → Odd b → ¬ InE b →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x :=
    fun a b ha hb hE ε hε => thm_1_3 a b ha hb ⟨1, p246b_adm_one a b hb hE⟩ ε hε
  have hB : ∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b → |b| ≤ 1000 →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
    intro a b ha hE hb1000 ε hε
    obtain ⟨P, hP⟩ := prop_5_2_table.2 a b ha hE hb1000
    exact thm_1_3 a b ha (p246b_odd_of_inE b hE) ⟨P, prop_5_2_table.1 _ hP⟩ ε hε
  refine ⟨hA, hB, ?_, ?_⟩
  · intro ε hε
    obtain ⟨x₁, h₁⟩ := hB 1 (-1) (Or.inl rfl) ⟨1, odd_one, Or.inl (by norm_num)⟩ (by norm_num) ε hε
    obtain ⟨x₂, h₂⟩ := hB (-1) (-1) (Or.inr rfl) ⟨1, odd_one, Or.inl (by norm_num)⟩ (by norm_num) ε hε
    refine ⟨max x₁ x₂, fun x hx => ⟨?_, ?_⟩⟩
    · exact lt_of_lt_of_le (h₁ x (le_of_max_le_left hx)) (p246b_cp_le _ _ _ _)
    · exact lt_of_lt_of_le (h₂ x (le_of_max_le_right hx)) (p246b_cp_le _ _ _ _)
  · intro a b ha hcase
    constructor
    · intro hinf
      by_contra hodd
      obtain ⟨n, hn, hcop⟩ := hinf.nonempty
      have hev : Even b := by simpa using hodd
      by_cases hb0 : b = 0
      · subst hb0
        have : n = 1 := by simpa using hcop
        have := hn.1
        omega
      · exact (ABCarmichael.classification.1 a b (by rcases ha with rfl | rfl <;> norm_num) hb0
          (by rcases ha with rfl | rfl <;> decide) hev n hn) hcop
    · intro hb
      have hmain : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
          x ^ ((1 : ℝ) / 108 - ε) < ABCarmichael.countPrimeTo a b (2 * b) x := by
        by_cases hE : InE b
        · exact hB a b ha hE (hcase.resolve_right (not_not.2 hE))
        · exact hA a b ha hb hE
      intro hfin
      set F := {n : ℕ | ABCarmichael.IsABCarmichael a b n ∧ Nat.Coprime n b.natAbs}.ncard with hF
      obtain ⟨x₀, hx₀⟩ := hmain (1 / 216) (by norm_num)
      set x : ℝ := max x₀ (((F : ℝ) + 1) ^ 216) with hx
      have hxx₀ : x₀ ≤ x := le_max_left _ _
      have hxF : ((F : ℝ) + 1) ^ 216 ≤ x := le_max_right _ _
      have h1 := hx₀ x hxx₀
      have hcnt : ABCarmichael.countPrimeTo a b (2 * b) x ≤ F := by
        unfold ABCarmichael.countPrimeTo
        refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ hfin)
        rintro n ⟨h1, h2, -⟩
        refine ⟨h1, ?_⟩
        rw [Int.natAbs_mul] at h2
        exact Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h2
      have hexp : (1 : ℝ) / 108 - 1 / 216 = ((216 : ℕ) : ℝ)⁻¹ := by norm_num
      have h2 : (F : ℝ) + 1 ≤ x ^ ((1 : ℝ) / 108 - 1 / 216) := by
        rw [hexp]
        calc (F : ℝ) + 1 = (((F : ℝ) + 1) ^ 216) ^ ((216 : ℕ) : ℝ)⁻¹ :=
              (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
          _ ≤ x ^ ((216 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hxF (by positivity)
      linarith
