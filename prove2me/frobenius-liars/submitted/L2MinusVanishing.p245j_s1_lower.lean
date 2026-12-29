import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_4_8_rankin_lower

open L2MinusVanishing

namespace P245JS1

lemma two_not_mem {w : ℝ} : 2 ∉ PwSet w := by
  intro h
  exact h.2.1 (by unfold Mw; exact Dvd.dvd.mul_right (by norm_num) _)

lemma genBy_odd {w : ℝ} {m : ℕ} (hm : m ∈ genBy (PwSet w)) : m % 2 = 1 := by
  obtain ⟨hm0, hmP⟩ := hm
  by_contra h
  have h2 : 2 ∣ m := by omega
  have : 2 ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, by omega⟩
  exact two_not_mem (hmP 2 this)

lemma genBy_mul {w : ℝ} {a b : ℕ} (ha : a ∈ genBy (PwSet w)) (hb : b ∈ genBy (PwSet w)) :
    a * b ∈ genBy (PwSet w) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp => ?_⟩
  rw [Nat.primeFactors_mul (by have := ha.1; omega) (by have := hb.1; omega)] at hp
  rcases Finset.mem_union.1 hp with h | h
  · exact ha.2 p h
  · exact hb.2 p h

end P245JS1

open P245JS1 Classical in
theorem solution :
    ∃ y₀ : ℝ, ∀ (w X : ℝ) (p₁ : ℕ), 5 ≤ w → p₁ ∈ PwSet w → p₁ % 4 = 3 → y₀ ≤ X / p₁ →
      (1 / 2 : ℝ) * ∏ p ∈ (Finset.Icc 1 ⌊(X / p₁) ^ (1 / 6 : ℝ)⌋₊).filter (fun p : ℕ => p ∈ PwSet w),
          (1 - 1 / (p : ℝ))⁻¹ ≤
        (1 + p₁) * ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => m ∈ genBy (PwSet w) ∧ m % 4 = 1),
          (1 : ℝ) / m := by
  obtain ⟨y₀, hy₀⟩ := lemma_4_8_rankin_lower
  refine ⟨max y₀ 1, fun w X p₁ hw hp₁ hp₁4 hy => ?_⟩
  have hp₁prime : p₁.Prime := hp₁.1
  have hp₁pos : (0 : ℝ) < p₁ := by exact_mod_cast hp₁prime.pos
  have hp₁1 : (1 : ℝ) ≤ p₁ := by exact_mod_cast hp₁prime.one_lt.le
  have hy1 : y₀ ≤ X / p₁ := (le_max_left _ _).trans hy
  have hy2 : 1 ≤ X / p₁ := (le_max_right _ _).trans hy
  set y := X / (p₁ : ℝ) with hydef
  have hyX : y ≤ X := by
    rw [hydef, div_le_iff₀ hp₁pos]; nlinarith [(le_div_iff₀ hp₁pos).1 hy2]
  have hX0 : 0 ≤ X := by
    have := (le_div_iff₀ hp₁pos).1 hy2; nlinarith
  have hall : ∀ p ∈ PwSet w, p.Prime := fun p hp => hp.1
  have hrank := hy₀ (PwSet w) y hall hy1
  refine hrank.trans ?_
  -- split the sum S(y)
  set A := (Finset.Icc 1 ⌊y⌋₊).filter (fun m : ℕ => m ∈ genBy (PwSet w)) with hA
  set S1set := (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => m ∈ genBy (PwSet w) ∧ m % 4 = 1) with hS1
  have hsplit : ∑ m ∈ A, (1 : ℝ) / m =
      ∑ m ∈ A.filter (fun m => m % 4 = 1), (1 : ℝ) / m +
        ∑ m ∈ A.filter (fun m => ¬ m % 4 = 1), (1 : ℝ) / m :=
    (Finset.sum_filter_add_sum_filter_not A _ _).symm
  have h1 : ∑ m ∈ A.filter (fun m => m % 4 = 1), (1 : ℝ) / m ≤ ∑ m ∈ S1set, (1 : ℝ) / m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [hA, hS1, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨hm.1.1.1, hm.1.1.2.trans (Nat.floor_le_floor hyX)⟩, hm.1.2, hm.2⟩
    · intro m _ _; positivity
  have h3 : ∑ m ∈ A.filter (fun m => ¬ m % 4 = 1), (1 : ℝ) / m ≤ p₁ * ∑ m ∈ S1set, (1 : ℝ) / m := by
    have himg : ∑ m ∈ A.filter (fun m => ¬ m % 4 = 1), (1 : ℝ) / m =
        p₁ * ∑ m ∈ (A.filter (fun m => ¬ m % 4 = 1)).image (fun m => p₁ * m), (1 : ℝ) / m := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp₁prime.pos h),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have : 0 < m := by
        simp only [hA, Finset.mem_filter, Finset.mem_Icc] at hm; omega
      push_cast
      field_simp
    rw [himg]
    apply mul_le_mul_of_nonneg_left _ hp₁pos.le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m' hm'
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
      simp only [hA, hS1, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨⟨hm1, hm2⟩, hmg⟩, hm4⟩ := hm
      have hodd := genBy_odd hmg
      have hm43 : m % 4 = 3 := by omega
      refine ⟨⟨by nlinarith [hp₁prime.pos], ?_⟩, genBy_mul ⟨hp₁prime.pos, fun p hp => ?_⟩ hmg, ?_⟩
      · apply Nat.le_floor
        push_cast
        have : (m : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).1 hm2
        rw [hydef, le_div_iff₀ hp₁pos] at this
        linarith
      · have : p ∈ p₁.primeFactors := hp
        rw [(Nat.Prime.primeFactors hp₁prime)] at this
        simp at this; subst this; exact hp₁
      · rw [Nat.mul_mod, hp₁4, hm43]
    · intro m _ _; positivity
  have hS : ∑ m ∈ A, (1 : ℝ) / m ≤ (1 + p₁) * ∑ m ∈ S1set, (1 : ℝ) / m := by
    rw [hsplit]; linarith
  exact hS
