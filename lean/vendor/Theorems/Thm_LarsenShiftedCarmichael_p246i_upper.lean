/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_upper`, Prove2Me theorem 9dd5e9c5-9ce9-50e2-b319-7d6af2f7a68d
  https://prove2.me/theorems/9dd5e9c5-9ce9-50e2-b319-7d6af2f7a68d
Statement by vincentmele, published 2026-12-30 06:10 UTC.
Proof used: accepted submission 1a3d3805-c61c-4d64-9644-9f74dab3789e by vincentmele,
  submitted 2026-12-30 06:34 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_upper.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 06:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_upper`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_upper

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246i_upper (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    dedekindZeta_residue K ≤ ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ (n - 1) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ Finset.Icc 1 k, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) ≤
          ((n : ℝ) + 1) ^ (8 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ (n - 1) * (k : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_upper

end LarsenShiftedCarmichael
