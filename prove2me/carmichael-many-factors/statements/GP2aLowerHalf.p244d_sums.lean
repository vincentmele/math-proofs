import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Theorems.Thm_ABCarmichaelOmega_p212e_pool

namespace GP2aLowerHalf

theorem p244d_sums {κ : ℕ} (P : Finset ℕ) (hP : P.Nonempty) (D η : ℝ) (L' : ℕ) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (qs : Fin κ → ℕ) (K B : ℝ)
    (hK : ((ABCarmichael.exceptionalChars P D η).ncard : ℝ) ≤ K)
    (hB : Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) ≤ B) :
    (∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
        (∫ θ in (0 : ℝ)..1,
          ABCarmichaelOmega.poolWeight P ρ x θ *
            ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖) ≤
      ∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ 1},
        (∫ θ in (0 : ℝ)..1,
          ABCarmichaelOmega.poolWeight P ρ x θ *
            ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * ABCarmichaelOmega.phase θ) / 2‖)) ∧
    (∑ᶠ x ∈ {x | x ∈ ABCarmichael.exceptionalChars P D η ∧ ¬ x.1 ∣ 1},
        (∫ θ in (0 : ℝ)..1, ABCarmichaelOmega.poolWeight P ρ x θ)) ≤ K * B := by
  sorry

end GP2aLowerHalf
