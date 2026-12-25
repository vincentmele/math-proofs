import Definitions.Def_NearCubicPrimality_Parameters
import P2MRelease.Close
import Proofs.Sol_NearCubicPrimality_uniform_character_ramp_count

theorem NearCubicPrimality.uniform_character_ramp_count (hGRH : NearCubicPrimality.DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (J : ℕ) (y : ℝ), 1 < y →
      let ramp (z : ℝ) : ℂ := ∑ n ∈ Finset.range (⌊z⌋₊+1),
        ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ (n:ZMod q)*((max (z/(n:ℝ)-1) 0:ℝ):ℂ)
      ‖ramp ((1+((2:ℝ)^J)⁻¹)*y) - ((1+((2:ℝ)^J)⁻¹:ℝ):ℂ)*ramp y‖ ≤
        C*((2:ℝ)^J)⁻¹*Real.sqrt y*((J:ℝ)+1)*(Real.log (56*q)+((J:ℝ)+1)) := by p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_ramp_count
