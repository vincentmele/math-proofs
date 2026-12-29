/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.p211m_trace_nec`, Prove2Me theorem da44f844-5652-5d50-b5df-049cec949b87
  https://prove2.me/theorems/da44f844-5652-5d50-b5df-049cec949b87
Statement by vincentmele, published 2026-12-24 19:29 UTC.
Proof used: accepted submission 9f792996-4460-4c1d-86d3-c24dd01d1b9e by vincentmele,
  submitted 2026-12-24 19:31 UTC, accepted 2026-12-24 19:32 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_p211m_trace_nec.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 19:29 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_p211m_trace_nec`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211m_trace_nec

namespace WilliamsVariants

theorem p211m_trace_nec (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      (((A ^ n).trace : ℤ) : ZMod n) = ((A.trace : ℤ) : ZMod n)) :
    n.Prime ∨ ShuniaWilliams.IsCarmichaelOfOrder 2 n := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211m_trace_nec

end WilliamsVariants
