import Mathlib
import Definitions.Def_L2MinusVanishing

namespace L2MinusVanishing

theorem p245e_fl_rem (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L κ α A₀' U' C₀ K y : ℝ) (m : ℕ) (Mc : ℝ)
    (hX : 1 ≤ Real.log X) (hy2 : 2 ≤ y) (hyX : y ≤ X)
    (hyr : y < X ^ α * Real.log X ^ (-C₀)) (hL : 1 ≤ L) (hm : 9 * A₀' ≤ m) (hA₀' : 1 ≤ A₀')
    (hMc : ∀ y' : ℝ, 2 ≤ y' → ∀ D : Finset ℕ, (∀ d ∈ D, Squarefree d ∧ (d : ℝ) ≤ y') →
      ∑ d ∈ D, (m : ℝ) ^ d.primeFactors.card / d ≤ Mc * Real.log y' ^ m) (hMc0 : 0 < Mc)
    (hR0 : CondR0 A P ω X L A₀') (hR1 : CondR1 A P ω X κ α U' C₀ K)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p ∈ P) :
    ∑ d ∈ (∏ p ∈ Q, p).divisors,
        (if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0) ≤
      Real.sqrt (K * X / Real.log X ^ (κ + U')) * Real.sqrt (2 * L * Mc * X * Real.log X ^ (m + 1)) := by
  sorry

end L2MinusVanishing
