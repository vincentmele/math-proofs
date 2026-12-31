/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_kernel`, Prove2Me theorem 235f1f2b-efc7-5fdf-bcfb-5d0104dd4557
  https://prove2.me/theorems/235f1f2b-efc7-5fdf-bcfb-5d0104dd4557
Statement by vincentmele, published 2026-12-30 02:13 UTC.
Proof used: accepted submission b27638cb-2a54-49a7-b2e1-5431ab0c506e by vincentmele,
  submitted 2026-12-30 02:14 UTC, accepted 2026-12-30 02:15 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_kernel.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_kernel`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_kernel

namespace LarsenShiftedCarmichael

theorem p246u_kernel (N : ℕ) (hN : 0 < N) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hodd : Odd (orderOf χ)) :
    ∃ H : Subgroup (ZMod N)ˣ, H ≠ ⊤ ∧ Odd H.index ∧
      ∀ z : ZMod N, χ z = 1 ↔ ∃ u ∈ H, (u : ZMod N) = z := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_kernel

end LarsenShiftedCarmichael
