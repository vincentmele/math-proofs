/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_atypical`, Prove2Me theorem bdc0c967-4275-525c-8ae3-c93e63c1cc91
  https://prove2.me/theorems/bdc0c967-4275-525c-8ae3-c93e63c1cc91
Statement by vincentmele, published 2026-12-30 00:45 UTC.
Proof used: accepted submission fa272b7c-466e-4028-b2a0-cb0b77cdb449 by vincentmele,
  submitted 2026-12-30 01:02 UTC, accepted 2026-12-30 01:04 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_atypical.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:45 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_atypical`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_atypical

namespace LarsenShiftedCarmichael

open Classical in
theorem p246r_atypical (Q₀ : Finset ℕ) (hQ : ∀ q ∈ Q₀, q.Prime) (y : ℝ) (hy : 1 ≤ y)
    (hQy : ∀ q ∈ Q₀, (q : ℝ) ≤ y) (s : ℕ) :
    (((Finset.Icc 1 ⌊y ^ s⌋₊).filter (fun n => ∃ χ : DirichletCharacter ℂ n, χ.IsPrimitive ∧
        (Q₀.card.choose (2 * s) : ℝ) / 4 <
          ‖∑ U ∈ Q₀.powersetCard (2 * s), χ ((∏ q ∈ U, q : ℕ) : ZMod n)‖)).card : ℝ) *
      (Q₀.card.choose (2 * s) : ℝ) ≤ 240 * y ^ (2 * s) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_atypical

end LarsenShiftedCarmichael
