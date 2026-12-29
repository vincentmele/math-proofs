import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

namespace GP2aLowerHalf

theorem conj2a_lower_half (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (ν : ℝ) (hν₀ : 1 / 2 < ν) (hν₁ : ν < 1) (k : ℝ → ℕ)
    (hk : Filter.Tendsto (fun x => nu (k x) x) Filter.atTop (nhds ν)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in Filter.atTop, x ^ (ν - ε) ≤ carmichaelCount (k x) x := by
  sorry

end GP2aLowerHalf
