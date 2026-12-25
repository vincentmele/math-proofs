import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211w_root_conclusion

namespace WilliamsVariants

theorem p211w_root_conclusion (n p₀ : ℕ) (hsq : Squarefree n) (hp₀ : p₀.Prime) (hp₀n : p₀ ∣ n)
    (hp₀mod : p₀ % 24 = 23) (hne : n ≠ p₀) (hM : n ≡ p₀ [MOD p₀ ^ 2 - 1])
    (hrest : ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ (p ^ 2 - 1) / 2 ∣ n - p) :
    ShuniaWilliams.IsWilliamsNumber n ∧ n % 24 = 23 ∧ Odd n.primeFactors.card ∧
      ∃ p₁ ∈ n.primeFactors, p₁ % 24 = 23 ∧ (p₁ ^ 2 - 1) ∣ (n - p₁) ∧
        ∀ p ∈ n.primeFactors, p ≠ p₁ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211w_root_conclusion

end WilliamsVariants
