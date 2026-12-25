import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_howe_construction_grh
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_construction_grh (hGRH : ABCarmichael.GRHStatement) (η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, X₀ ≤ x → ∀ L : ℕ, 2 ≤ L → ∀ P : Finset ℕ,
      (∀ p ∈ P, InHoweP m L p ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x) →
      x ^ (1 / 2 + η) * Real.log (L * x) ≤ (P.card : ℝ) →
      x ^ (2 + η) * Real.log L ≤ (P.card : ℝ) ^ 3 →
      ∃ n : ℕ, InHoweC m L n ∧ 2 ≤ n.primeFactors.card ∧ ∀ p ∈ n.primeFactors, p ∈ P := by p2m_close @P2MRelease.sol_HigherCarmichael_howe_construction_grh

end HigherCarmichael
