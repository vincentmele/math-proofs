import Definitions.Def_NearCubicPrimality_Parameters
import P2MRelease.Close
import Proofs.Sol_NearCubicPrimality_uniform_character_prime_count

open NearCubicPrimality

theorem NearCubicPrimality.uniform_character_prime_count (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 4 ≤ x →
      let P := (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ x/2 < (r:ℝ) ∧ (r:ℝ) ≤ x)
      ‖(∑ r ∈ P, χ (r : ZMod M)) - (if χ = 1 then ((∫ v in x/2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M:ℝ)*x) := by p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_prime_count
