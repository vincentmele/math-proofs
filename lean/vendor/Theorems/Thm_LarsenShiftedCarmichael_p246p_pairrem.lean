/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_pairrem`, Prove2Me theorem 6229b30e-d8f8-5617-90a8-04d73439adeb
  https://prove2.me/theorems/6229b30e-d8f8-5617-90a8-04d73439adeb
Statement by vincentmele, published 2026-12-29 18:24 UTC.
Proof used: accepted submission a9c9dd91-c4fc-4f3c-9322-37e97f24fc98 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_pairrem.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_pairrem`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_pairrem

namespace LarsenShiftedCarmichael

theorem p246p_pairrem (h M : ℕ) (a r : ℤ) (K₁ K₂ d : ℕ) (hh : 0 < h) (hM : 0 < M)
    (ha : a = 1 ∨ a = -1) (hK : K₁ ≤ K₂) (hd : Squarefree d)
    (hdq : ∀ q ∈ d.primeFactors, ¬ q ∣ 2 * h * M) :
    |(({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧ (d : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℕ) : ℝ) -
        2 ^ d.primeFactors.card * (((K₂ : ℝ) - K₁) / (M * d))| ≤ 2 ^ d.primeFactors.card := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_pairrem

end LarsenShiftedCarmichael
