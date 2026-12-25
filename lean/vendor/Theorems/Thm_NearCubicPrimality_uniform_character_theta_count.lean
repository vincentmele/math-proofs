import Definitions.Def_NearCubicPrimality_Parameters
import P2MRelease.Close
import Proofs.Sol_NearCubicPrimality_uniform_character_theta_count

open NearCubicPrimality

theorem NearCubicPrimality.uniform_character_theta_count (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 2 ≤ x →
      ‖(∑ r ∈ Finset.Icc 0 ⌊x⌋₊, if Nat.Prime r then ((Real.log r:ℝ):ℂ) * χ (r:ZMod M) else 0) -
        (if χ = 1 then (x:ℂ) else 0)‖ ≤ C * Real.sqrt x * Real.log x * Real.log ((M:ℝ)*x) := by p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_theta_count
