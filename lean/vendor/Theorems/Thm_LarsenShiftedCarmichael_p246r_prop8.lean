/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_prop8`, Prove2Me theorem a7f1501a-91e4-5926-a028-8af296318999
  https://prove2.me/theorems/a7f1501a-91e4-5926-a028-8af296318999
Statement by vincentmele, published 2026-12-30 00:49 UTC.
Proof used: accepted submission a9312fb8-fa81-4035-a9ae-9a9890ce82b4 by vincentmele,
  submitted 2026-12-30 01:04 UTC, accepted 2026-12-30 01:06 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_prop8.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:49 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_prop8`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_prop8

namespace LarsenShiftedCarmichael

theorem p246r_prop8 (N : ℕ) (G : ℝ) (hG : 1 ≤ G) (hNG : G < N) (Q₀ : Finset ℕ)
    (hQ : ∀ q ∈ Q₀, q.Prime) :
    ∃ R ⊆ Q₀, (R.card : ℝ) ≤ 1 + Real.logb 2 G ∧
      ∀ Q ⊆ Q₀ \ R, (Nat.gcd N (∏ q ∈ Q, q) : ℝ) < N / G := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_prop8

end LarsenShiftedCarmichael
