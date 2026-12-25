import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_extremal_carmichael
open ABCarmichael

namespace ABCarmichaelOmega

theorem extremal_carmichael (hGRH : GRHStatement) :
    ((∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsABCarmichael 1 1 n →
        (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ 1 + η) ∧
      (∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsABCarmichael 1 1 n ∧
        1 - η ≤ (n.primeFactors.card : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ∧
    ((∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsABCarmichael 1 1 n →
        1 - η ≤ Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ))) ∧
      (∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ IsABCarmichael 1 1 n ∧
        Real.log ((n.primeFactors.sup id : ℕ) : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 1 + η)) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_extremal_carmichael

end ABCarmichaelOmega
