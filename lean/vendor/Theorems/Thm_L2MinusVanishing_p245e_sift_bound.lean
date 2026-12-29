/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_sift_bound`, Prove2Me theorem 2fe1d241-3f9e-5a2c-875a-41422089d028
  https://prove2.me/theorems/2fe1d241-3f9e-5a2c-875a-41422089d028
Statement by vincentmele, published 2026-12-27 01:40 UTC.
Proof used: accepted submission adfe3861-c3d0-46b4-a36a-50f58d14b5ea by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_sift_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:40 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_sift_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_sift_bound

namespace L2MinusVanishing

theorem p245e_sift_bound (x y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hx : 0 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) ≤
      x / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) else 0) +
        ∑ d ∈ (∏ p ∈ Q, p).divisors, if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card else 0 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_sift_bound

end L2MinusVanishing
