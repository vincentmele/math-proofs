/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246i_kernel`, Prove2Me theorem 599a4ec0-a296-59b2-92fd-2fe877741f5d
  https://prove2.me/theorems/599a4ec0-a296-59b2-92fd-2fe877741f5d
Statement by vincentmele, published 2026-12-30 06:10 UTC.
Proof used: accepted submission 5b6e0350-e012-4753-9c41-7d61ad3773e9 by vincentmele,
  submitted 2026-12-30 07:36 UTC, accepted 2026-12-30 11:02 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246i_kernel.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 06:10 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_kernel`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246i_kernel

namespace LarsenShiftedCarmichael

open NumberField in
theorem p246i_kernel (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : Module.finrank ℚ K = n)
    (hn2 : 2 ≤ n) :
    ∃ (Z₀ : ℝ) (F : ℝ → ℝ),
      |Z₀| ≤ Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K ∧
      (∀ w : ℝ, 0 < w → |F w| ≤ ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) *
          |(discr K : ℝ)| ^ (1 + 1 / (2 * (n : ℝ))) * w ^ ((n : ℝ) - 1 / 2 - 1 / (2 * (n : ℝ)))) ∧
      (∀ w z : ℝ, 0 < z → z ≤ w →
        |∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * F (w + (l : ℝ) * z)| ≤
          ((n : ℝ) + 1) ^ (16 * ((n : ℝ) + 1)) * z ^ n * |(discr K : ℝ)| ^ (1 / (2 * (n : ℝ))) *
            w ^ (1 / 2 - 1 / (2 * (n : ℝ)))) ∧
      (∀ y : ℝ, 0 < y →
        Summable (fun m : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m + 1} : ℝ) /
            ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)) ∧
        ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℝ) *
            (y - (m : ℝ)) ^ n / (n.factorial : ℝ) =
          dedekindZeta_residue K * y ^ (n + 1) / ((n + 1).factorial : ℝ) + Z₀ * y ^ n / (n.factorial : ℝ) +
            ∑' m : ℕ, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m + 1} : ℝ) /
              ((m : ℝ) + 1) ^ (n + 1) * F (((m : ℝ) + 1) * y)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246i_kernel

end LarsenShiftedCarmichael
