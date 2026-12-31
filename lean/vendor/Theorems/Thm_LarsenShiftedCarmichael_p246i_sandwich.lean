/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_sandwich`, Prove2Me theorem ec4773dd-390e-5c71-a2a7-4e6bb6a6304e
  https://prove2.me/theorems/ec4773dd-390e-5c71-a2a7-4e6bb6a6304e
Statement by vincentmele, published 2026-12-30 05:27 UTC.
Proof used: accepted submission e7690e98-8d93-4659-8ed0-5a2bf81b848a by vincentmele,
  submitted 2026-12-30 05:46 UTC, accepted 2026-12-30 05:47 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_sandwich.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_sandwich`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_sandwich

namespace LarsenShiftedCarmichael

open NumberField nonZeroDivisors in
theorem p246i_sandwich (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn1 : 1 ≤ n) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 < z) :
    z ^ n * (Nat.card {I : (Ideal (𝓞 K))⁰ // ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x} : ℝ) ≤
        ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) ∧
      ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) ≤
        z ^ n * (Nat.card {I : (Ideal (𝓞 K))⁰ //
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℕ) : ℝ) ≤ x + (n : ℝ) * z} : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_sandwich

end LarsenShiftedCarmichael
