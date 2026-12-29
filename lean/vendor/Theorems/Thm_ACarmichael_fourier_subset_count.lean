/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ACarmichael.fourier_subset_count`, Prove2Me theorem 8b162be4-dbd2-5b89-855e-1ea0eaaee970
  https://prove2.me/theorems/8b162be4-dbd2-5b89-855e-1ea0eaaee970
Statement by vincentmele, published 2026-12-22 15:15 UTC.
Proof used: accepted submission e20f9e51-ec52-419e-8840-46f467fb417d by vincentmele,
  submitted 2026-12-22 15:19 UTC, accepted 2026-12-22 15:46 UTC;
  its module is `vendor/Proofs/Sol_ACarmichael_fourier_subset_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 15:15 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ACarmichael_fourier_subset_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_fourier_subset_count
open Real Filter
open scoped Topology

namespace ACarmichael

theorem fourier_subset_count {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (J : Finset κ) (g : ι → G) (h : κ → G) (m : ℕ) (c δ : ℝ)
    (hm : 0 < m) (h2m : 2 * m ≤ I.card) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbig : 8 * (Fintype.card G : ℝ) ≤ Real.exp (c * m / 2))
    (hchern : 8 * (Fintype.card G : ℝ) * Real.exp (-(δ ^ 2 * m / 3)) ≤ 1)
    (T : Finset (G →* ℂ))
    (hT : ∑ χ ∈ T, ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ ≤ 1 / 8)
    (hchar : ∀ χ : G →* ℂ, χ ≠ 1 →
      χ ∈ T ∨ c * I.card ≤ ∑ i ∈ I, (1 - (χ (g i)).re)) :
    2 ^ J.card * ((I.card : ℝ) / m) ^ ((1 - δ) * m) / (2 * (Fintype.card G : ℝ)) ≤
      (((I.powerset ×ˢ J.powerset).filter (fun BK : Finset ι × Finset κ =>
        (∏ i ∈ BK.1, g i) * (∏ j ∈ BK.2, h j) = 1 ∧
        (1 - δ) * m ≤ (BK.1.card : ℝ) ∧ (BK.1.card : ℝ) ≤ (1 + δ) * m)).card : ℝ) := by
  p2m_close @P2MRelease.sol_ACarmichael_fourier_subset_count

end ACarmichael
