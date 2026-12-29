/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.lcmUpTo_facts`, Prove2Me theorem 534ee954-8313-5a6e-8415-cc4cae398ced
  https://prove2.me/theorems/534ee954-8313-5a6e-8415-cc4cae398ced
Statement by vincentmele, published 2026-12-26 21:06 UTC.
Proof used: accepted submission 33560de8-66f7-4976-83c1-87d9c59f7673 by vincentmele,
  submitted 2026-12-27 01:08 UTC, accepted 2026-12-27 01:11 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_lcmUpTo_facts.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 21:06 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_lcmUpTo_facts`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_lcmUpTo_facts

namespace GP2aLowerHalf

theorem lcmUpTo_facts :
    (∀ y : ℝ, 1 ≤ y → ∀ n : ℕ, 1 ≤ n → (n ∣ lcmUpTo y ↔ (primePowerPart n : ℝ) ≤ y)) ∧
    (∀ y : ℝ, 1 ≤ y → ∀ Y : ℝ, 1 < Y →
      ((supply Y y).card : ℤ) = (PiStar Y y : ℤ) - (PiStar (Real.sqrt Y) y : ℤ)) ∧
    (∀ Cπ : ℝ, 1 ≤ Cπ →
      (∀ t : ℝ, 2 ≤ t → (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ Cπ * t / Real.log t) →
      ∀ y : ℝ, 2 ≤ y →
        Real.log (lcmUpTo y : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y ∧
          (Nat.primeCounting ⌊y⌋₊ : ℝ) * Real.log y ≤ Cπ * y) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_lcmUpTo_facts

end GP2aLowerHalf
