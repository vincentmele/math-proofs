import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_count
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_count (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) (g : ℤ) (R : ℕ) (hRk : k ≤ R) (p : ℝ) (hp : p ≤ subsetProductSizeProb P' qs ρ L g R) :
    p * 2 ^ k * (ρ⁻¹) ^ (R - k) ≤
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod L) = (g : ZMod L) ∧
          BK.1.card + BK.2.card = R)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_count

end ABCarmichaelOmega
