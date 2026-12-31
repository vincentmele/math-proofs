/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_perron`, Prove2Me theorem 5e80b9e8-41b5-5da0-a66a-f6d790c42083
  https://prove2.me/theorems/5e80b9e8-41b5-5da0-a66a-f6d790c42083
Statement by vincentmele, published 2026-12-30 06:48 UTC.
Proof used: accepted submission 6bb021c1-b631-457f-b3f7-202cccca2a28 by vincentmele,
  submitted 2026-12-30 06:49 UTC, accepted 2026-12-30 06:51 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_perron.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 06:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_perron`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_perron

namespace LarsenShiftedCarmichael

theorem p246i_perron (K : Type) [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 1 < c)
    (y : ℝ) (hy : 0 < y) :
    ((∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Nat.card {I : Ideal (NumberField.RingOfIntegers K) // Ideal.absNorm I = m} : ℝ) *
          (y - (m : ℝ)) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + (k : ℂ) + (t : ℂ) * Complex.I) *
        NumberField.dedekindZeta K ((c : ℂ) + (t : ℂ) * Complex.I) /
          ∏ j ∈ Finset.range (k + 1), ((c : ℂ) + (t : ℂ) * Complex.I + (j : ℂ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_perron

end LarsenShiftedCarmichael
