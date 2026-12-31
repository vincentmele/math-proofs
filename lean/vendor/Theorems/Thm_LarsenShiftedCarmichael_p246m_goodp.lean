/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246m_goodp`, Prove2Me theorem 17ca91ed-cc78-5587-850c-fa9bccc61dfd
  https://prove2.me/theorems/17ca91ed-cc78-5587-850c-fa9bccc61dfd
Statement by vincentmele, published 2026-12-29 17:46 UTC.
Proof used: accepted submission a7d627de-3832-454d-a32f-16ecf8092e06 by vincentmele,
  submitted 2026-12-29 17:58 UTC, accepted 2026-12-29 18:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246m_goodp.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:46 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_goodp`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246m_goodp

namespace LarsenShiftedCarmichael

theorem p246m_goodp (β : ℝ) (hβ : 0 < β) (hβ' : β < 3 / 5) :
    ∃ c₀ y₀ : ℝ, 0 < c₀ ∧ ∀ y : ℝ, y₀ ≤ y → ∃ G : Finset ℕ,
      c₀ * y ^ ((1 : ℝ) / 6) / Real.log y ≤ (G.card : ℝ) ∧
        ∀ p ∈ G, p.Prime ∧ y ^ ((1 : ℝ) / 6) / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ^ ((1 : ℝ) / 6) ∧
          ∑ q ∈ (Finset.Icc 1 ⌊((y - 1) / (2 * (p : ℝ))) ^ β⌋₊).filter (fun q => 2 * p ∣ q),
              apError (((2 * p : ℕ) : ℝ) * ((y - 1) / (2 * (p : ℝ)))) q ≤
            ((y - 1) / (2 * (p : ℝ))) / Real.log ((y - 1) / (2 * (p : ℝ))) ^ 5 := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246m_goodp

end LarsenShiftedCarmichael
