/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lc_reduction`, Prove2Me theorem 6df5dd31-2778-5bc9-975e-e6ab2b58eee3
  https://prove2.me/theorems/6df5dd31-2778-5bc9-975e-e6ab2b58eee3
Statement by vincentmele, published 2026-12-30 19:01 UTC.
Proof used: accepted submission 23a2fa87-6bdb-4db5-98ea-b5293888f3bd by vincentmele,
  submitted 2026-12-30 19:43 UTC, accepted 2026-12-30 19:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lc_reduction.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:01 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lc_reduction`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lc_reduction

namespace LarsenShiftedCarmichael

theorem lc_reduction (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Nat.Coprime P₀ m ∧ r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧
      IsLCCompatible r' (P₀ * m) ∧ Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧
      ∃ t : ℤ, LCClass r' (P₀ * m) t ∧ t ≡ 1 [ZMOD 12] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lc_reduction

end LarsenShiftedCarmichael
