import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants

namespace WilliamsVariants

open Polynomial Classical in
theorem frobenius_inert_count :
    ∃ c : ℝ, 0 < c ∧ ∀ (m t : ℕ) (D : ℤ), 1 < m → Odd m → (t ^ 2 + 1) % m = 0 →
      (D % 4 = 0 ∨ D % 4 = 1) →
      (∀ p : ℕ, p.Prime → p % 48 = 35 → p % m = t % m → jacobiSym D p = -1) →
      ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
          IsSNumber n ∧ ShuniaWilliams.IsCarmichael n ∧
          (∀ p ∈ n.primeFactors, jacobiSym D p = -1) ∧ jacobiSym D n = -1 ∧
          ∀ P Q : ℤ, P ^ 2 - 4 * Q = D →
            quadPoly n P Q ∣ X ^ n - (C (P : ZMod n) - X))).card : ℝ) := by
  sorry

end WilliamsVariants
