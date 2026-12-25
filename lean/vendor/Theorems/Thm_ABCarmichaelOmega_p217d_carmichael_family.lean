import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217d_carmichael_family
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217d_carmichael_family (hGRH : GRHStatement) (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ n : ℕ, IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧
      (k : ℝ) ≤ Real.log n ∧ Real.log n ≤ k * Real.log k / (1 - η) ∧
      Real.log ((n.primeFactors.sup id : ℕ) : ℝ) ≤ Real.log k / (1 - η) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217d_carmichael_family

end ABCarmichaelOmega
