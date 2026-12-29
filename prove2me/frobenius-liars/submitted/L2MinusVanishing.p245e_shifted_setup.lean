import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245Es

lemma sifted_eq (t z : ℝ) :
    siftedCount (shiftedSeq t) {p : ℕ | 5 ≤ p} z = Ssifted t z := by
  classical
  unfold siftedCount shiftedSeq Ssifted
  rw [Multiset.filter_map, Multiset.card_map]
  have : ((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
      ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → (ℓ : ℝ) < z → ¬ ℓ ∣ p ^ 2 - 1) =
      (((Finset.Icc 1 ⌊t⌋₊).filter fun p : ℕ => p.Prime ∧ p % 4 = 3)).filter
        (fun p : ℕ => ∀ ℓ : ℕ, ℓ.Prime → ℓ ∈ {p : ℕ | 5 ≤ p} → (ℓ : ℝ) < z → ¬ (ℓ : ℤ) ∣ (p : ℤ) ^ 2 - 1) := by
    ext p
    simp only [Finset.mem_filter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hp, hp1, hp2, h⟩
      refine ⟨⟨hp, hp1, hp2⟩, fun ℓ hℓ h5 hz hd => h ℓ hℓ h5 hz ?_⟩
      have hp1' : 1 ≤ p ^ 2 := by have := hp1.one_lt; nlinarith
      have : ((ℓ : ℤ)) ∣ (((p ^ 2 - 1 : ℕ)) : ℤ) := by
        rw [Nat.cast_sub hp1']; push_cast; exact hd
      exact_mod_cast this
    · rintro ⟨⟨hp, hp1, hp2⟩, h⟩
      refine ⟨hp, hp1, hp2, fun ℓ hℓ h5 hz hd => h ℓ hℓ h5 hz ?_⟩
      have hp1' : 1 ≤ p ^ 2 := by have := hp1.one_lt; nlinarith
      have : ((ℓ : ℤ)) ∣ (((p ^ 2 - 1 : ℕ)) : ℤ) := by exact_mod_cast hd
      rw [Nat.cast_sub hp1'] at this; push_cast at this; exact this
  rw [this]
  rfl

lemma W_eq (z : ℝ) : sieveW omegaShifted z = Vprod z := by
  classical
  unfold sieveW Vprod
  symm
  rw [← Finset.prod_subset (s₁ := (Finset.range ⌈z⌉₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) < z))
    (s₂ := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z))]
  · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have h5 := (Finset.mem_filter.1 hℓ).2.2.1
    have hl : (5 : ℝ) ≤ ℓ := by exact_mod_cast h5
    unfold omegaShifted
    rw [if_pos h5]
    have : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have : (ℓ : ℝ) ≠ 0 := by linarith
    field_simp
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
  · intro p hp hnot
    simp only [Finset.mem_filter, not_and] at hp hnot
    have : ¬ 5 ≤ p := fun h => hnot hp.1 hp.2.1 h hp.2.2
    unfold omegaShifted
    rw [if_neg this]; simp

end P245Es

open P245Es in
theorem solution :
    VanishesOff {p : ℕ | 5 ≤ p} omegaShifted ∧ Omega1 omegaShifted 2 ∧
      (∀ t z : ℝ, siftedCount (shiftedSeq t) {p : ℕ | 5 ≤ p} z = Ssifted t z) ∧
      (∀ z : ℝ, sieveW omegaShifted z = Vprod z) := by
  refine ⟨?_, ?_, sifted_eq, W_eq⟩
  · intro p hp hnot
    have : ¬ 5 ≤ p := hnot
    unfold omegaShifted
    rw [if_neg this]
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    by_cases h5 : 5 ≤ p
    · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
      unfold omegaShifted
      rw [if_pos h5]
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have e : 2 * (p : ℝ) / ((p : ℝ) - 1) / p = 2 / ((p : ℝ) - 1) := by field_simp
      rw [e]
      constructor
      · positivity
      · rw [div_le_iff₀ h1]; linarith
    · unfold omegaShifted
      rw [if_neg h5]
      simp
      linarith
