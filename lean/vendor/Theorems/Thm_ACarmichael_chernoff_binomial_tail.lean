/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ACarmichael.chernoff_binomial_tail`, Prove2Me theorem 17099cef-8751-5ddc-b2df-c97ee92c2bd7
  https://prove2.me/theorems/17099cef-8751-5ddc-b2df-c97ee92c2bd7
Statement by vincentmele, published 2026-12-22 15:14 UTC.
Proof used: accepted submission 2aad5df4-c054-4870-b174-60cf9c8c67e8 by vincentmele,
  submitted 2026-12-22 15:33 UTC, accepted 2026-12-22 15:34 UTC;
  its module is `vendor/Proofs/Sol_ACarmichael_chernoff_binomial_tail.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 15:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ACarmichael_chernoff_binomial_tail`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_chernoff_binomial_tail
open Real Filter
open scoped Topology

namespace ACarmichael

theorem chernoff_binomial_tail (n m : ℕ) (δ : ℝ) (hm : 0 < m) (hmn : m ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => δ * m < |(j : ℝ) - m|),
        (n.choose j : ℝ) * ((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)
      ≤ 2 * Real.exp (-(δ ^ 2 * m / 3)) := by
  p2m_close @P2MRelease.sol_ACarmichael_chernoff_binomial_tail

end ACarmichael
