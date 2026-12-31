/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_eu_local`, Prove2Me theorem 704a3239-3389-5cf5-873f-ab0199d4f701
  https://prove2.me/theorems/704a3239-3389-5cf5-873f-ab0199d4f701
Statement by vincentmele, published 2026-12-30 05:24 UTC.
Proof used: accepted submission 3f72cdd8-3e3e-40dc-8b91-a43cf962c26f by vincentmele,
  submitted 2026-12-30 05:29 UTC, accepted 2026-12-30 05:30 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_eu_local.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_local`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_eu_local

namespace LarsenShiftedCarmichael

open PowerSeries in
theorem p246n_eu_local (s : ℕ) (hs : 3 ≤ s) (g : ℕ) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i) (hds : ∑ i, d i ≤ s)
    (φ : ℝ) (hφ : -1 ≤ φ ∧ φ ≤ (s : ℝ) - 1) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 3 / 5) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| * x ^ k ≤
        Real.exp (2 * s)) ∧
    (φ = ((Finset.univ.filter fun i => d i = 1).card : ℝ) - 1 →
      (∑ k ∈ Finset.range (K + 1), |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| *
          x ^ k ≤ Real.exp (3 * s * x)) ∧
      (2 * s * x ≤ 1 → ∑ k ∈ Finset.range (K + 1),
          |coeff k ((1 + C φ * X) * (∏ i, (1 - X ^ d i)) * PowerSeries.mk 1)| * x ^ k ≤
            Real.exp (5 * s ^ 2 * x ^ 2))) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_local

end LarsenShiftedCarmichael
