/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_abel`, Prove2Me theorem cfd276b4-b9d0-57c6-b5d7-9210354b61b8
  https://prove2.me/theorems/cfd276b4-b9d0-57c6-b5d7-9210354b61b8
Statement by vincentmele, published 2026-12-30 06:09 UTC.
Proof used: accepted submission 806c8b64-95af-4463-9d9e-05f266880856 by vincentmele,
  submitted 2026-12-30 06:16 UTC, accepted 2026-12-30 06:17 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_abel.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 06:09 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_abel`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_abel

namespace LarsenShiftedCarmichael

theorem p246i_abel (a : ℕ → ℝ) (ha : ∀ m : ℕ, 0 ≤ a m) (B α : ℝ) (hα : 1 ≤ α)
    (hP : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Finset.Icc 1 k, a m ≤ B * (k : ℝ) ^ α) :
    (∀ θ X : ℝ, 0 < θ → θ < 1 → α = 1 → 1 ≤ X →
        ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, a m * (m : ℝ) ^ (-θ) ≤ B / (1 - θ) * X ^ (1 - θ)) ∧
      (∀ θ X : ℝ, α < θ → 1 ≤ X →
        Summable (fun m : ℕ => a (m + 1) * ((m : ℝ) + 1) ^ (-θ)) ∧
          ∑' m : ℕ, (if X < (m : ℝ) + 1 then a (m + 1) * ((m : ℝ) + 1) ^ (-θ) else 0) ≤
            B * α * 2 ^ θ * (1 + 1 / (θ - α)) * X ^ (α - θ)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_abel

end LarsenShiftedCarmichael
