/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_hyperbola`, Prove2Me theorem a75ed7a0-ac96-5453-821c-3c38a154f18e
  https://prove2.me/theorems/a75ed7a0-ac96-5453-821c-3c38a154f18e
Statement by vincentmele, published 2026-12-30 04:48 UTC.
Proof used: accepted submission e1207982-518b-4cf1-ab88-0d4b1c174795 by vincentmele,
  submitted 2026-12-30 05:08 UTC, accepted 2026-12-30 05:09 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_hyperbola.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 04:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_hyperbola`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_hyperbola

namespace LarsenShiftedCarmichael

theorem p246n_hyperbola (g a : ℕ → ℝ) (X D : ℝ) (hD : 1 ≤ D) (hDX : D ≤ X) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ x ∈ n.divisorsAntidiagonal, g x.1 * a x.2 =
      ∑ d ∈ Finset.Icc 1 ⌊D⌋₊, g d * ∑ m ∈ Finset.Icc 1 ⌊X / d⌋₊, a m +
        ∑ m ∈ Finset.Icc 1 ⌊X / D⌋₊, a m * ∑ d ∈ Finset.Icc 1 ⌊X / m⌋₊, g d -
        (∑ d ∈ Finset.Icc 1 ⌊D⌋₊, g d) * ∑ m ∈ Finset.Icc 1 ⌊X / D⌋₊, a m := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_hyperbola

end LarsenShiftedCarmichael
