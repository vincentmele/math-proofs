import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_type_patterns


namespace WilliamsVariants

theorem type_patterns (n : ℕ) (hn : ShuniaWilliams.IsWilliamsNumber n) :
    (∀ p ∈ n.primeFactors, 2 ≤ lev n p ∧ lev n p ≤ lev n n) ∧
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p) →
      lev n q ≤ lev n p ∧ ((q ^ 2 - 1) ∣ (n - q) ↔ lev n q = lev n p)) ∧
    ((∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, lev n p = lev n q) →
      ((∀ p ∈ n.primeFactors, (p ^ 2 - 1) ∣ (n - p)) ↔ Odd n.primeFactors.card) ∧
      ((∀ p ∈ n.primeFactors, ¬ (p ^ 2 - 1) ∣ (n - p)) ↔ Even n.primeFactors.card)) ∧
    (∀ e₀ : ℕ, (∀ p ∈ n.primeFactors, e₀ ≤ lev n p) → (∃ q ∈ n.primeFactors, e₀ < lev n q) →
      Even (n.primeFactors.filter (fun p => lev n p = e₀)).card) ∧
    ((n % 4 = 3 ∨ n % 3 = 2) → Odd n.primeFactors.card) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_type_patterns

end WilliamsVariants
