import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem p246n_euler : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ s : ℕ, 3 ≤ s → ∀ (a f : ℕ → ℝ) (B : Finset ℕ),
    a 1 = 1 → (∀ m n, m.Coprime n → a (m * n) = a m * a n) →
    (∀ ℓ, ℓ.Prime → ∃ (g : ℕ) (d : Fin g → ℕ), (∀ i, 1 ≤ d i) ∧ ∑ i, d i ≤ s ∧
      ∀ k, a (ℓ ^ k) = Nat.card {e : Fin g → ℕ // ∑ i, e i * d i = k}) →
    f 1 = 1 → (∀ m n, m.Coprime n → f (m * n) = f m * f n) →
    (∀ ℓ k, ℓ.Prime → 2 ≤ k → f (ℓ ^ k) = 0) →
    (∀ ℓ, ℓ.Prime → -1 ≤ f ℓ ∧ f ℓ ≤ (s : ℝ) - 1) →
    (∀ ℓ, ℓ.Prime → ℓ ∉ B → f ℓ = a ℓ - 1) → B.card ≤ 3 →
    ∃ h : ℕ → ℝ, (∀ q, 1 ≤ q → f q = ∑ x ∈ q.divisorsAntidiagonal,
        (∑ y ∈ x.1.divisorsAntidiagonal, ((ArithmeticFunction.moebius y.1 : ℤ) : ℝ) * a y.2) * h x.2) ∧
      ∀ N : ℕ, ∑ e ∈ Finset.Icc 1 N, |h e| * (e : ℝ) ^ (-(1 - 1 / ((s : ℝ) + 1))) ≤
        Real.exp (A₁ * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1)) := by
  sorry

end LarsenShiftedCarmichael
