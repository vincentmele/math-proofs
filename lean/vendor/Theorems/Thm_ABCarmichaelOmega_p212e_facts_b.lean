import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_facts_b
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_facts_b (α ε e₁ CL : ℝ) (hα₀ : 0 < α) (hε : 0 < ε) (he₁ : 0 < e₁)
    (he₁ε : e₁ ≤ ε * α / 4) (he₁8 : e₁ ≤ 1 / 32) (hCL : 0 ≤ CL) :
    ∀ᶠ x : ℝ in Filter.atTop, (1 / x ^ α + (Real.log 2 + e₁ * Real.log x) / (α * Real.log x) +
        (CL + 2) / (α * (Real.log x) ^ 2) ≤ ε ∧
      Real.log (10 * (((⌈8 * (Real.log 40500 + e₁ * Real.log x)⌉₊ + 1 : ℕ) : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α ∧
      1 < x ^ α ∧ 1 < x) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_facts_b

end ABCarmichaelOmega
