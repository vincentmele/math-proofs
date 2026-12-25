import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212d_class_c
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_class_c {k : ℕ} (P P' : Finset ℕ) (hPP : P' ⊆ P) (qs : Fin k → ℕ) (L : ℕ) [NeZero L]
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (hcop : ∀ p ∈ P', Nat.Coprime p L)
    (hcopq : ∀ j, Nat.Coprime (qs j) L) (ϑ : DirichletCharacter ℂ L) (θ : ℝ) :
    (1 - 2 * ρ) ^ (P \ P').card *
      ‖(∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
          ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2)‖ ≤
      poolWeight P ρ ⟨ϑ.conductor, ϑ.primitiveCharacter⟩ θ *
        ∏ j, ‖(1 + ϑ.primitiveCharacter ((qs j : ℕ) : ZMod ϑ.conductor) *
          phase θ) / 2‖ := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_class_c

end ABCarmichaelOmega
