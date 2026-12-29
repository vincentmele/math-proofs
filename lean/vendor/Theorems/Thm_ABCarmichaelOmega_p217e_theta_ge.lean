/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichaelOmega.p217e_theta_ge`, Prove2Me theorem f963fee2-0959-5642-80bc-f6b1fcd20b8a
  https://prove2.me/theorems/f963fee2-0959-5642-80bc-f6b1fcd20b8a
Statement by vincentmele, published 2026-12-25 04:39 UTC.
Proof used: accepted submission 069de847-72e3-4cd2-8cef-ed35ad3469e1 by vincentmele,
  submitted 2026-12-25 04:44 UTC, accepted 2026-12-25 04:45 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichaelOmega_p217e_theta_ge.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-25 04:39 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_theta_ge`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_ABCarmichaelOmega_p217e_theta_ge

namespace ABCarmichaelOmega

theorem p217e_theta_ge (δ : ℝ) (hδ : 0 < δ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) * Real.log R + (1 - δ) * R * Real.log (Real.log R) ≤
        ∑ i ∈ Finset.range R, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichaelOmega_p217e_theta_ge

end ABCarmichaelOmega
