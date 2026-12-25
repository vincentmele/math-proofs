import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p212e_numk
open ABCarmichael

namespace ABCarmichaelOmega

theorem p212e_numk (x : ℝ) (N k n' m : ℕ) (hx : 1 < x) (hlam : 0 < Real.log x) (hN : 0 < N)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hn' : n' + 4 * k = N) (h4 : 4 * m ≤ n')
    (hρ : 16 * (k : ℝ) * m ≤ 0.18 * n')
    (hKb : 60 * ((k : ℝ) + 1) * (135 * x / (N * Real.log x)) * (0.71 : ℝ) ^ k ≤ 1) :
    ((1 - 2 * ((m : ℝ) / n')) ^ (N - n'))⁻¹ *
      (3 / 2 * (0.71 : ℝ) ^ k * (15 * x / ((1 / 3 : ℝ) ^ 2 * N * Real.log x)) *
        Real.sqrt (Real.pi / (6 * m))) ≤ 1 / (40 * ((k : ℝ) + 1) * Real.sqrt m) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p212e_numk

end ABCarmichaelOmega
