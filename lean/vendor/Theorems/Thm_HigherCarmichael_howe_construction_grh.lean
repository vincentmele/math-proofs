/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.howe_construction_grh`, Prove2Me theorem 3e28fe2e-e71c-594a-b0dd-ad66d899a94e
  https://prove2.me/theorems/3e28fe2e-e71c-594a-b0dd-ad66d899a94e
Statement by vincentmele, published 2026-12-24 16:25 UTC.
Proof used: accepted submission b48542d9-9bc5-4a1a-83dc-e2be46102472 by vincentmele,
  submitted 2026-12-24 16:56 UTC, accepted 2026-12-24 17:13 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_howe_construction_grh.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 16:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_howe_construction_grh`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_howe_construction_grh
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem howe_construction_grh (hGRH : ABCarmichael.GRHStatement) (η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, X₀ ≤ x → ∀ L : ℕ, 2 ≤ L → ∀ P : Finset ℕ,
      (∀ p ∈ P, InHoweP m L p ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x) →
      x ^ (1 / 2 + η) * Real.log (L * x) ≤ (P.card : ℝ) →
      x ^ (2 + η) * Real.log L ≤ (P.card : ℝ) ^ 3 →
      ∃ n : ℕ, InHoweC m L n ∧ 2 ≤ n.primeFactors.card ∧ ∀ p ∈ n.primeFactors, p ∈ P := by p2m_close @P2MRelease.sol_HigherCarmichael_howe_construction_grh

end HigherCarmichael
