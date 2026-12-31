/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246r_dm`, Prove2Me theorem 9c6c8c46-3345-595c-836d-e33b2e1fa56a
  https://prove2.me/theorems/9c6c8c46-3345-595c-836d-e33b2e1fa56a
Statement by vincentmele, published 2026-12-30 00:51 UTC.
Proof used: accepted submission 8112f716-7bad-4e79-bd71-4440d135834e by vincentmele,
  submitted 2026-12-30 01:14 UTC, accepted 2026-12-30 01:16 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246r_dm.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:51 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_dm`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246r_dm

namespace LarsenShiftedCarmichael

theorem p246r_dm (y Y : ℝ) (hy : 1 ≤ y) (hY : 1 ≤ Y) (ℓ k : ℕ) (hℓ : ℓ ≤ 6) (hk : 1 ≤ k)
    (Q₀ : Finset ℕ)
    (hQ : ∀ q ∈ Q₀, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ)
    (hbig : ∀ q ∈ Q₀, ∀ p ∈ ((q - 1) / 2).primeFactors, Y ≤ (p : ℝ)) :
    (∀ q ∈ Q₀, ∑ q' ∈ Q₀.filter (fun q' => q' ≠ q ∧
        ¬ Disjoint ((q - 1) / 2).primeFactors ((q' - 1) / 2).primeFactors),
        ∏ a ∈ ((q' - 1) / 2).primeFactors \ ((q - 1) / 2).primeFactors, (Y / a) ≤
      2 ^ ℓ * (Y ^ (ℓ - 1) * (1 + Real.log y))) ∧
    (∀ p ∈ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors),
      ∀ C ⊆ Q₀.biUnion (fun q => ((q - 1) / 2).primeFactors), C.card ≤ (k - 1) * (ℓ + 1) →
        ∑ q ∈ Q₀.filter (fun q => p ∈ ((q - 1) / 2).primeFactors),
          ∏ a ∈ ((q - 1) / 2).primeFactors \ C, (Y / a) ≤
        (7 * (k : ℝ)) ^ 6 * (Y ^ (ℓ - 1) * (1 + Real.log y))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246r_dm

end LarsenShiftedCarmichael
