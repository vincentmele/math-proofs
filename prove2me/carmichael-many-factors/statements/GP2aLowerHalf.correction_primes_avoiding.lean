import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega

namespace GP2aLowerHalf

theorem correction_primes_avoiding (hGRH : ABCarmichael.GRHStatement) :
    ∃ C₁ X₀ : ℝ, 1 ≤ C₁ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∀ k₀ : ℕ, 1 ≤ k₀ → ∀ A : Set (ZMod k₀), A.Nonempty → (∀ t ∈ A, IsUnit t) →
    ∀ P : Finset ℕ, (∀ p ∈ P, ABCarmichael.IsAdmissible k₀ A p ∧ Real.sqrt X < p ∧ (p : ℝ) ≤ X) →
    ∀ D η : ℝ, X ≤ D → 0 < η → η ≤ 1 / 3 →
    10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * P.card →
    ∀ κ : ℕ, 1 ≤ κ → 18 * (κ : ℝ) ^ 2 * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ F : Finset ℕ, (∀ q ∈ F, q.Prime) →
      61 * (κ : ℝ) * (F.card : ℝ) * (Nat.totient k₀ : ℝ) * Real.log X ≤ X →
    ∀ rel : ℕ → ℕ → Prop,
      (∀ q q' : ℕ, ABCarmichael.IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        ABCarmichael.IsAdmissible k₀ A q' → 0.55 * X < q' → (q' : ℝ) < 0.95 * X → rel q q' → rel q' q) →
      (∀ q : ℕ, ABCarmichael.IsAdmissible k₀ A q → 0.55 * X < q → (q : ℝ) < 0.95 * X →
        {q' : ℕ | ABCarmichael.IsAdmissible k₀ A q' ∧ 0.55 * X < q' ∧ (q' : ℝ) < 0.95 * X ∧
          q' ≠ q ∧ rel q q'}.ncard ≤ 2) →
    ∀ w : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ → ℝ,
      (∀ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
        ContinuousOn (w x) (Set.Icc 0 1) ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x θ) →
    ∃ qs : Fin κ → ℕ, Function.Injective qs ∧
      (∀ j, ABCarmichael.IsAdmissible k₀ A (qs j) ∧ 0.55 * X < qs j ∧ (qs j : ℝ) < 0.95 * X ∧ qs j ∉ F) ∧
      (∀ i j, i ≠ j → ¬ rel (qs i) (qs j)) ∧
      ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀},
          (∫ θ in (0 : ℝ)..1,
            w x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) ≤
        3 / 2 * (0.71 : ℝ) ^ κ *
          ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ k₀}, (∫ θ in (0 : ℝ)..1, w x θ) := by
  sorry

end GP2aLowerHalf
