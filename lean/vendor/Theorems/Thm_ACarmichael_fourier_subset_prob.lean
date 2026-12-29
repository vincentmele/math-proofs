/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ACarmichael.fourier_subset_prob`, Prove2Me theorem 434d8fe2-29c0-556e-aeb5-d59598136f9d
  https://prove2.me/theorems/434d8fe2-29c0-556e-aeb5-d59598136f9d
Statement by vincentmele, published 2026-12-22 15:14 UTC.
Proof used: accepted submission 0275f3c7-32ae-4216-b169-90f43742f93f by vincentmele,
  submitted 2026-12-22 15:45 UTC, accepted 2026-12-22 15:46 UTC;
  its module is `vendor/Proofs/Sol_ACarmichael_fourier_subset_prob.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 15:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ACarmichael_fourier_subset_prob`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ACarmichael_fourier_subset_prob
open Real Filter
open scoped Topology

namespace ACarmichael

theorem fourier_subset_prob {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (J : Finset κ) (g : ι → G) (h : κ → G) (m : ℕ) (c : ℝ)
    (hm : 0 < m) (h2m : 2 * m ≤ I.card) (hc : 0 < c)
    (hbig : 8 * (Fintype.card G : ℝ) ≤ Real.exp (c * m / 2))
    (T : Finset (G →* ℂ))
    (hT : ∑ χ ∈ T, ∏ j ∈ J, ‖(1 + χ (h j)) / 2‖ ≤ 1 / 8)
    (hchar : ∀ χ : G →* ℂ, χ ≠ 1 →
      χ ∈ T ∨ c * I.card ≤ ∑ i ∈ I, (1 - (χ (g i)).re)) :
    3 / (4 * (Fintype.card G : ℝ)) ≤
      ∑ B ∈ I.powerset, ∑ K ∈ J.powerset,
        (if (∏ i ∈ B, g i) * (∏ j ∈ K, h j) = 1 then
          ((m : ℝ) / I.card) ^ B.card * (1 - (m : ℝ) / I.card) ^ (I.card - B.card)
            * (1 / 2 : ℝ) ^ J.card
         else 0) := by
  p2m_close @P2MRelease.sol_ACarmichael_fourier_subset_prob

end ACarmichael
