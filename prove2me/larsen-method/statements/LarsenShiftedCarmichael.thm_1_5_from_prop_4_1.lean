import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

theorem thm_1_5_from_prop_4_1 (hseed : SeedProperty (1 / 108)) (m₀ : ℕ) (hm₀ : 0 < m₀)
    (hodd : Odd m₀) (hsq : Squarefree m₀) (ℓ₀ : ℕ) (hℓ₀ : 0 < ℓ₀) (h4 : ¬ 4 ∣ ℓ₀) (q₀ : ℕ)
    (hq₀ : 0 < q₀) (a₀ : ℤ) (hcop : Int.gcd a₀ q₀ = 1) (h2 : Int.gcd (a₀ - 1) q₀ = 2) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) <
        ({N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x ∧ Nat.Coprime N (2 * m₀) ∧
          N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
          ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((m₀ : ℤ) * N - 1)}.ncard : ℝ) := by
  sorry

end LarsenShiftedCarmichael
