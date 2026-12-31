/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246a_lc_resid`, Prove2Me theorem f7388733-82d2-50a2-a898-a28e5151f91c
  https://prove2.me/theorems/f7388733-82d2-50a2-a898-a28e5151f91c
Statement by vincentmele, published 2026-12-30 19:09 UTC.
Proof used: accepted submission 861655b9-37e2-42a8-90ce-77ed3b0ff5c8 by vincentmele,
  submitted 2026-12-30 19:17 UTC, accepted 2026-12-30 19:20 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246a_lc_resid.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:09 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_resid`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246a_lc_resid

namespace LarsenShiftedCarmichael

theorem p246a_lc_resid (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) :
    ∃ (ρ : ℤ) (μ : ℕ), 0 < μ ∧ r = (Int.gcd r m : ℤ) * ρ ∧ m = Int.gcd r m * μ ∧
      Int.gcd ρ μ = 1 ∧ Odd (Int.gcd r m) ∧
      (3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m) ∧
      (¬ 3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m → Int.gcd r m % 3 = 1) ∧
      (¬ 4 ∣ lambdaA (-1) (Int.gcd r m) → Int.gcd r m % 4 = 1) ∧
      (3 ∣ lambdaA (-1) (Int.gcd r m) → 3 ∣ m → r % 3 = 2) ∧
      (4 ∣ lambdaA (-1) (Int.gcd r m) → 4 ∣ m → r % 4 = 3) ∧
      (3 ∣ Int.gcd r m → 3 ∣ μ → ρ % 3 = 1) ∧
      (3 ∣ μ → ρ % 3 ≠ 0) ∧ (2 ∣ μ → ρ % 2 = 1) ∧ (4 ∣ m → 4 ∣ μ) ∧
      (3 ∣ m → 3 ∣ Int.gcd r m ∨ 3 ∣ μ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_resid

end LarsenShiftedCarmichael
