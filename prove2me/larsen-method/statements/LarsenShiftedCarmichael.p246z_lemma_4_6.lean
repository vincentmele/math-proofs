import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246z_lemma_4_6 (x z : ℝ) (t J a j Hmax M : ℕ) (C K : Finset ℕ) (Bf : Finset ℕ → Finset ℕ)
    (hx : 8 ≤ x) (hz : 1 ≤ z) (hxz : x < z ^ (t + 1))
    (hC : ∀ p ∈ C, p.Prime ∧ x < p) (hJ : 0 < J) (hJN : J ≤ C.card)
    (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ a ≤ (Bf T).card ∧ ∏ p ∈ Bf T, p ≤ M)
    (hK : ∀ k ∈ K, (k : ℝ) ≤ x ∧ k % 4 = 2 ∧ (∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p) ∧
      2 ^ padicValNat 2 (Nat.totient k) ≤ Hmax)
    (hN : Hmax ^ 2 * J ^ 4 < C.card) (hj : 1 ≤ j) (hjJ : 4 * j ≤ J ^ 2)
    (hM4 : (M : ℝ) ^ 4 ≤ (z / 2) ^ j)
    (hM2 : 32 * ((j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < (M : ℝ) ^ 2)
    (hRj : 16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < ((C.card : ℝ) / J) ^ a) :
    ∃ E ⊆ K, (E.card : ℝ) ≤ x / Real.log x ^ 2 ∧ ∀ k ∈ K, k ∉ E →
      ∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k → ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
        (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
        ∃ m : ℕ, Odd m ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ m ≡ τ ^ m [MOD k] := by
  sorry

end LarsenShiftedCarmichael
