import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217a_final
open ABCarmichael

namespace ABCarmichaelOmega

theorem p217a_final (x α η ε CL L nn : ℝ) (R k : ℕ) (hx : 1 < x) (hη : 0 < η) (hCL : 0 ≤ CL)
    (hy : 1 < x ^ α)
    (hR1 : x ^ α * Real.log x ≤ R) (hR2 : (R : ℝ) ≤ x ^ (1 - η))
    (hk : (k : ℝ) ≤ Real.log x)
    (hnn1 : 4 * x ^ (1 - η) ≤ nn) (hnn2 : nn ≤ x)
    (hL : 1 ≤ L) (hlogL : Real.log L ≤ (CL + 1) * x ^ α)
    (hB1 : 1 / x ^ α + Real.log (x / nn) / (η * Real.log x) +
      (CL + 2) / (η * (Real.log x) ^ 2) ≤ ε)
    (hB2 : Real.log (10 * ((k : ℝ) + 1)) + Real.log x / 2 ≤ x ^ α) :
    Real.exp ((1 - ε) * R * Real.log (x / R)) ≤
      (nn / R) ^ (R - k) / (10 * L * ((k : ℝ) + 1) * Real.sqrt R) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217a_final

end ABCarmichaelOmega
