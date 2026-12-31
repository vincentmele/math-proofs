/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.prop_5_5_sieve_counts`, Prove2Me theorem e52f5e12-7d9d-5987-9443-80da81e78a3d
  https://prove2.me/theorems/e52f5e12-7d9d-5987-9443-80da81e78a3d
Statement by vincentmele, published 2026-12-27 17:53 UTC.
Proof used: accepted submission e64b7de9-83b9-425e-98df-47a4709cbddf by vincentmele,
  submitted 2026-12-29 18:40 UTC, accepted 2026-12-29 18:42 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_prop_5_5_sieve_counts.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 17:53 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5_sieve_counts`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_prop_5_5_sieve_counts

namespace LarsenShiftedCarmichael

theorem prop_5_5_sieve_counts :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ a b : ℤ, (a = 1 ∨ a = -1) → InE b →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n₂ : ℕ in Filter.atTop, (n₂ : ℝ) ^ (1 - ε) ≤ (P2set a T n₂).card) ∧
      (∀ᶠ n₂ : ℕ in Filter.atTop, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n₃ : ℕ in Filter.atTop, (n₃ : ℝ) ^ (1 - ε) ≤ (P3set a b T n₂ n₃).card) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_prop_5_5_sieve_counts

end LarsenShiftedCarmichael
