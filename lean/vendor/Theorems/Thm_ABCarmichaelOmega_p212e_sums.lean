import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_sums
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_sums {k : ℕ} (P : Finset ℕ) (hP : P.Nonempty) (D : ℝ) (k₀ L' : ℕ)
    (hcop : Nat.gcd L' k₀ = 1) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (qs : Fin k → ℕ) (K B : ℝ)
    (hK : ((exceptionalChars P D (1 / 3 : ℝ)).ncard : ℝ) ≤ K)
    (hB : Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) ≤ B) :
    (∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
        (∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖) ≤
      ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀},
        (∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖)) ∧
    (∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀},
        (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ)) ≤ K * B := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_sums

end ABCarmichaelOmega
