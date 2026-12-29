/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cp_count`, Prove2Me theorem 711ae822-0d2c-5296-a6a4-b6e4961f5881
  https://prove2.me/theorems/711ae822-0d2c-5296-a6a4-b6e4961f5881
Statement by vincentmele, published 2026-12-23 04:40 UTC.
Proof used: accepted submission d0548502-2ed3-4719-8872-2d993c243dc9 by vincentmele,
  submitted 2026-12-23 04:48 UTC, accepted 2026-12-23 04:49 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cp_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 04:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cp_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cp_count
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cp_count (P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ P'.card) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (M : ℕ) (hM : 0 < M) (g : ℤ)
    (hprob : 3 / (4 * (M : ℝ)) ≤ subsetProductProb P' qs ((m : ℝ) / P'.card) M g)
    (hch : 8 * (M : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1) :
    (2 : ℝ) ^ k / (2 * M) * ((P'.card : ℝ) / m) ^ ((1 - δ) * m) ≤
      ((((P'.powerset ×ˢ (Finset.univ : Finset (Fin k)).powerset).filter
        (fun BK : Finset ℕ × Finset (Fin k) =>
          ((((∏ p ∈ BK.1, p) * ∏ j ∈ BK.2, qs j : ℕ)) : ZMod M) = (g : ZMod M) ∧
          (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cp_count

end ABCarmichael
