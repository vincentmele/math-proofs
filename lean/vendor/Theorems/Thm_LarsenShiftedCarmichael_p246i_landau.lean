/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_landau`, Prove2Me theorem 7e1a23cd-7b6c-5301-8f45-3391a7fa0706
  https://prove2.me/theorems/7e1a23cd-7b6c-5301-8f45-3391a7fa0706
Statement by vincentmele, published 2026-12-30 05:27 UTC.
Proof used: accepted submission 8c404698-44ea-41d6-afc3-17166e30ce29 by vincentmele,
  submitted 2026-12-30 06:10 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_landau.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:27 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_landau`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_landau

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246i_landau (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) (x z : ℝ) (hx : 2 * Real.sqrt |(discr K : ℝ)| ≤ x)
    (hz : z = |(discr K : ℝ)| ^ (1 / ((n : ℝ) + 1)) * x ^ (((n : ℝ) - 1) / ((n : ℝ) + 1))) :
    |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) *
          ∑ m ∈ Finset.Icc 1 ⌊x + (l : ℝ) * z⌋₊,
            (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) * (x + (l : ℝ) * z - (m : ℝ)) ^ n /
              (n.factorial : ℝ) -
        dedekindZeta_residue K * x * z ^ n| ≤
      ((n : ℝ) * dedekindZeta_residue K +
          ((n : ℝ) + 1) ^ (28 * ((n : ℝ) + 1)) * Real.log |(discr K : ℝ)| ^ n) * z ^ (n + 1) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_landau

end LarsenShiftedCarmichael
