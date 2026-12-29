/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186cu_Rlim`, Prove2Me theorem 68218c1c-bb4c-5b26-899e-7db9906c8c58
  https://prove2.me/theorems/68218c1c-bb4c-5b26-899e-7db9906c8c58
Statement by vincentmele, published 2026-12-23 07:51 UTC.
Proof used: accepted submission b4073935-4517-49cb-bcc0-42a1c3d61f49 by vincentmele,
  submitted 2026-12-23 07:58 UTC, accepted 2026-12-23 07:59 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186cu_Rlim.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 07:51 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186cu_Rlim`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cu_Rlim
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cu_Rlim (A Cd C₁ E₀ η β δ : ℝ) (hA : 0 < A) (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E₀)
    (hη : 0 < η) (hη2 : η < 1 / 2) (hβ0 : 0 < β) (hβη : β + η < 1 / 2) (hδ : 0 < δ) :
    ∃ σ δ₂ : ℝ, 0 < σ ∧ 3 * σ < 1 / 2 - η ∧ 0 < δ₂ ∧ δ₂ < A ∧ ∀ᶠ x : ℝ in atTop,
      (2 + σ) / ((1 / 2 - η - 3 * σ) * Real.log x) * (1 + 1 / (x ^ β - 1)) *
        (((x + 1) * (A + σ) + x ^ (1 - σ) * (C₁ * Real.log x)) *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ β < p), (1 : ℝ) / p) +
          (x + 1) * Cd *
          (∑ p ∈ (Finset.range (⌊x ^ (1 / 2 + η + σ)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x ^ (1 / 2 + η - σ) < p), (1 : ℝ) / p)) ≤
      (4 / (1 - 2 * η) * Real.log ((1 / 2 + η) / β) + δ) *
        (x / (Real.log x + Real.log 2) * (A - δ₂) - E₀ * (x / Real.log x ^ 2)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cu_Rlim

end ABCarmichael
