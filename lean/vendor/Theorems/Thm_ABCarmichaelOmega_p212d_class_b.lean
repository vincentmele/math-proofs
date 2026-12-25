import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212d_class_b
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212d_class_b {k : ℕ} (P P' : Finset ℕ) (hPP : P' ⊆ P) (qs : Fin k → ℕ) (L : ℕ) [NeZero L]
    (D η ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hLD : (L : ℝ) ≤ D)
    (hcop : ∀ p ∈ P', Nat.Coprime p L) (ϑ : DirichletCharacter ℂ L)
    (hnot : (⟨ϑ.conductor, ϑ.primitiveCharacter⟩ : Σ f : ℕ, DirichletCharacter ℂ f) ∉
      ABCarmichael.exceptionalChars P D η) (θ : ℝ) :
    ‖(∏ p ∈ P', ((ρ : ℂ) * (ϑ (p : ZMod L) * phase θ) + ((1 - ρ : ℝ) : ℂ))) *
        ∏ j, ((1 + ϑ ((qs j : ℕ) : ZMod L) * phase θ) / 2)‖ ≤
      Real.exp (-(ρ * (1 - ρ) * ((P'.card : ℝ) - η * P.card - ((P \ P').card : ℝ)))) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212d_class_b

end ABCarmichaelOmega
