/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_bt_recip`, Prove2Me theorem 2fcb7e6d-097c-5b86-8267-4759e8083902
  https://prove2.me/theorems/2fcb7e6d-097c-5b86-8267-4759e8083902
Statement by vincentmele, published 2026-12-30 02:12 UTC.
Proof used: accepted submission a5cc3618-824a-4ea8-8d46-803acde7413a by vincentmele,
  submitted 2026-12-30 02:21 UTC, accepted 2026-12-30 02:23 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_bt_recip.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:12 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_bt_recip`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_bt_recip

namespace LarsenShiftedCarmichael

theorem p246u_bt_recip :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (A B : ℝ), 1 ≤ r → 2 * (r : ℝ) ≤ A → A ≤ B →
      ∑ ℓ ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun ℓ : ℕ => ℓ.Prime ∧ A < (ℓ : ℝ) ∧ ℓ ≡ 1 [MOD r]), (1 : ℝ) / ℓ ≤
        C * (Real.log (B / A) + 1) / (Nat.totient r * Real.log (A / r)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_bt_recip

end LarsenShiftedCarmichael
