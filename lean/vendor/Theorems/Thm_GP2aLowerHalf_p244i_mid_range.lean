/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244i_mid_range`, Prove2Me theorem 05b197d1-ba78-5c59-a250-28b6da41d114
  https://prove2.me/theorems/05b197d1-ba78-5c59-a250-28b6da41d114
Statement by vincentmele, published 2026-12-27 13:04 UTC.
Proof used: accepted submission 3bd2f05e-d6ff-4d85-b940-2dd317e036b9 by vincentmele,
  submitted 2026-12-27 13:22 UTC, accepted 2026-12-27 13:23 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244i_mid_range.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 13:04 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244i_mid_range`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244i_mid_range

namespace GP2aLowerHalf

theorem p244i_mid_range (x t s : ℝ) (k : ℕ) (hx : 1 < x) (ht : 0 < t) :
    ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
        x ^ t ≤ (n : ℝ) ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ x ^ s}.ncard : ℝ) ≤
      x ^ (t + s) + x ^ (1 - t) *
        ∑ m ∈ (Finset.Icc 1 ⌊x ^ (t + s)⌋₊).filter
          (fun m => Squarefree m ∧ m.primeFactors.card ≤ k), (1 : ℝ) / (carmLambda m : ℝ) := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244i_mid_range

end GP2aLowerHalf
