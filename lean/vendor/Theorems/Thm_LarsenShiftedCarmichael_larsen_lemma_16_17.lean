/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.larsen_lemma_16_17`, Prove2Me theorem df0f11a8-5257-5179-805d-37352dcad66f
  https://prove2.me/theorems/df0f11a8-5257-5179-805d-37352dcad66f
Statement by vincentmele, published 2026-12-29 18:25 UTC.
Proof used: accepted submission eefbcde6-0dab-4d05-ad84-afca909fb11c by vincentmele,
  submitted 2026-12-29 19:27 UTC, accepted 2026-12-29 19:30 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_larsen_lemma_16_17.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_16_17`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_larsen_lemma_16_17

namespace LarsenShiftedCarmichael

theorem larsen_lemma_16_17 (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) :
    ∃ (m' : ℕ) (r' : ℤ), 0 < m' ∧ m ∣ m' ∧ r' ≡ r [ZMOD m] ∧ IsCompatible r' m' ∧
      (∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r' m' t) ∧
      (∃ t : ℤ, PlusMinusOne12 t ∧ Mod12Second r' m' t) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_16_17

end LarsenShiftedCarmichael
