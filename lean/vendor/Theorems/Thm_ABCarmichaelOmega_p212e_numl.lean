import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_numl
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_numl (N k n' m : ℕ) (D : ℝ) (hD : 0 < D) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n') (h36 : 36 * k ≤ N)
    (hlog : Real.log (40 * ((k : ℝ) + 1)) + Real.log D + 1 ≤ (m : ℝ) / 8) :
    40 * ((k : ℝ) + 1) * D * Real.sqrt m *
      Real.exp (-(((m : ℝ) / n') * (1 - (m : ℝ) / n') *
        ((n' : ℝ) - (1 / 3 : ℝ) * N - ((N - n' : ℕ) : ℝ)))) ≤ 1 := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_numl

end ABCarmichaelOmega
