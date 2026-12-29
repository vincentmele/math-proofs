/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245e_fl_sift`, Prove2Me theorem 48a9433c-c2df-5a0a-a798-fe6636faef35
  https://prove2.me/theorems/48a9433c-c2df-5a0a-a798-fe6636faef35
Statement by vincentmele, published 2026-12-27 01:41 UTC.
Proof used: accepted submission c77fecb9-0e3b-4429-82b9-57aebfa0b6fe by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245e_fl_sift.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 01:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_sift`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245e_fl_sift

namespace L2MinusVanishing

theorem p245e_fl_sift (A : Multiset ℤ) (ω : ℕ → ℝ) (X y : ℝ) (hy : 1 ≤ y) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 0 < ω p ∧ ω p < p) :
    ((A.filter (fun a : ℤ => ∀ p ∈ Q, ¬ (p : ℤ) ∣ a)).card : ℝ) ≤
      X / (∑ l ∈ (∏ p ∈ Q, p).divisors,
            if (l : ℝ) ^ 2 ≤ y then ∏ p ∈ l.primeFactors, ω p / ((p : ℝ) - ω p) else 0) +
        ∑ d ∈ (∏ p ∈ Q, p).divisors,
          if (d : ℝ) ≤ y then (3 : ℝ) ^ d.primeFactors.card * |sieveRem A ω X d| else 0 := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245e_fl_sift

end L2MinusVanishing
