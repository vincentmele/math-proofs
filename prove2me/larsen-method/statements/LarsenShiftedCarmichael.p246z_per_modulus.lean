import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246z_per_modulus (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) (J : ℕ) (hJ : 0 < J)
    (Bf : Finset ℕ → Finset ℕ) (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T)
    (k Hmax : ℕ) (hk4 : k % 4 = 2) (hCk : ∀ p ∈ C, Nat.Coprime p k)
    (hH : 2 ^ padicValNat 2 (Nat.totient k) ≤ Hmax) (hN : Hmax ^ 2 * J ^ 4 < C.card) :
    (∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k → ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
      (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
      ∃ m : ℕ, Odd m ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ m ≡ τ ^ m [MOD k]) ∨
    (∃ q : ℕ, Odd q ∧ 1 < q ∧ q ∣ k ∧
      ((C.powersetCard J).filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)).card * J ^ 2 ≤
        C.card.choose J) := by
  sorry

end LarsenShiftedCarmichael
