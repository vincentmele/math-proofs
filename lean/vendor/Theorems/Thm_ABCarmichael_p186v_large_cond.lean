/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `ABCarmichael.p186v_large_cond`, Prove2Me theorem 5a49e46d-6ed1-5d8e-a867-e6629fa92c41
  https://prove2.me/theorems/5a49e46d-6ed1-5d8e-a867-e6629fa92c41
Statement by vincentmele, published 2026-12-23 08:52 UTC.
Proof used: accepted submission 4466b76b-d801-4ca6-adda-37fb9fdd2cef by vincentmele,
  submitted 2026-12-23 09:03 UTC, accepted 2026-12-23 09:06 UTC;
  its module is `vendor/Proofs/Sol_ABCarmichael_p186v_large_cond.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-23 08:52 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_ABCarmichael_p186v_large_cond`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ArtinBV
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186v_large_cond

namespace ABCarmichael

theorem p186v_large_cond (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → ∀ R : ℕ, 1 ≤ R →
      (R : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B) →
        ∑ d ∈ Finset.Ioc R (2 * R), (1 / (d.totient : ℝ)) *
            ∑ χ ∈ ArtinPrimitiveRoots.primChars d, ‖ArtinPrimitiveRoots.psiChar χ X‖
          ≤ C * X * (Real.log X ^ 4 / R + Real.log X ^ (-A)) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186v_large_cond

end ABCarmichael
