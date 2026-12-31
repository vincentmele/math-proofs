/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_cs`, Prove2Me theorem b48ce0c2-065f-5299-abaa-626960e36c4e
  https://prove2.me/theorems/b48ce0c2-065f-5299-abaa-626960e36c4e
Statement by vincentmele, published 2026-12-30 02:10 UTC.
Proof used: accepted submission db9b2df5-263f-456f-bf1f-2863bd6eed31 by vincentmele,
  submitted 2026-12-30 02:13 UTC, accepted 2026-12-30 02:15 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_cs.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_cs`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_cs

namespace LarsenShiftedCarmichael

theorem p246u_cs (K D : Finset ℕ) (P : ℕ → Finset ℕ) (hP : ∀ k ∈ K, P k ⊆ D)
    (A B E θ : ℝ) (hA : A ≤ ∑ k ∈ K, ((P k).card : ℝ)) (hB : (K.card : ℝ) ≤ B)
    (hE : ∑ d ∈ D, ∑ d' ∈ D, ((K.filter fun k => d ∈ P k ∧ d' ∈ P k).card : ℝ) ≤ E)
    (hθ : 0 ≤ θ) (hBθ : B * θ ≤ A / 2) (hA0 : 0 < A) :
    A ^ 2 / (4 * E) ≤ ((K.filter fun k => θ ≤ ((P k).card : ℝ)).card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_cs

end LarsenShiftedCarmichael
