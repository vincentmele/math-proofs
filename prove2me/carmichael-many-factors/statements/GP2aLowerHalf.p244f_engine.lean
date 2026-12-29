import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem p244f_engine (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Real.sqrt X * Real.log X ^ 2 * Real.log (3 * D)) ≤ η ^ 2 * P.card →
    ∀ κ : ℕ, 1 ≤ κ → 18 * (κ : ℝ) ^ 2 * Real.log X ≤ X →
    ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime) → 61 * (κ : ℝ) * (F.card : ℝ) * Real.log X ≤ X →
    ∀ n' m : ℕ, 1 ≤ m → m < n' → n' ≤ P.card →
    (m : ℝ) / n' ≤ η → (m : ℝ) / n' ≤ 1 / 4 →
    η * P.card + ((P.card - n' : ℕ) : ℝ) ≤ 3 * η * n' →
    ((1 - 2 * ((m : ℝ) / n')) ^ (P.card - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ κ * (15 * X / (η ^ 2 * P.card * Real.log X)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((κ : ℝ) + 1) * Real.sqrt m) →
    40 * ((κ : ℝ) + 1) * D * Real.sqrt m *
      ((3 * η) ^ ((m : ℤ) - ⌈(κ : ℝ) / 2⌉) *
        Real.exp (4 / 3 * ((m : ℝ) / n') * m + (m : ℝ) ^ 2 / (5 * η ^ 2 * n'))) ≤ 1 →
    ∃ qs : Fin κ → ℕ, Function.Injective qs ∧
      (∀ j, (qs j).Prime ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ F) ∧
      ∀ L' : ℕ, 1 ≤ L' → (L' : ℝ) ≤ D →
      ∀ P' : Finset ℕ, P' ⊆ P → P'.card = n' → (∀ j, qs j ∉ P') →
      (∀ p ∈ P', Nat.Coprime p L') → (∀ j, Nat.Coprime (qs j) L') →
      ∀ g : ℤ, IsCoprime g (L' : ℤ) →
        1 / (10 * (Nat.totient L' : ℝ) * ((κ : ℝ) + 1) * Real.sqrt m) ≤
          ABCarmichaelOmega.subsetProductSizeProb P' qs ((m : ℝ) / n') L' g (m + κ / 2) := by
  sorry

end GP2aLowerHalf
