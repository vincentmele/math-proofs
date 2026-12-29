/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.prop_3_1_density`, Prove2Me theorem effaa358-570e-5bf8-b567-4cbe2a673843
  https://prove2.me/theorems/effaa358-570e-5bf8-b567-4cbe2a673843
Statement by vincentmele, published 2026-12-26 20:27 UTC.
Proof used: accepted submission 4a2ebaa2-6e72-49d0-8efd-0e791b8b5704 by vincentmele,
  submitted 2026-12-27 02:33 UTC, accepted 2026-12-27 02:36 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_prop_3_1_density.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_prop_3_1_density`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_prop_3_1_density

namespace L2MinusVanishing

theorem prop_3_1_density :
    (∀ x : ℝ, 3 ≤ x →
      (Zcount x : ℤ) = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 9)).card : ℤ) +
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % 12 = 1)).card : ℤ) - 1 - (piAP x 12 1 : ℤ) -
          (V1count x : ℤ)) ∧
    (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(Zcount x : ℝ) - (x / 6 - (piAP x 12 1 : ℝ) - (V1count x : ℝ))| ≤ C) ∧
    (∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |(Vstar x : ℝ) - (x / 3 - (Nat.primeCounting ⌊x⌋₊ : ℝ) + (piAP x 12 1 : ℝ) + (V1count x : ℝ))| ≤ C) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_prop_3_1_density

end L2MinusVanishing
