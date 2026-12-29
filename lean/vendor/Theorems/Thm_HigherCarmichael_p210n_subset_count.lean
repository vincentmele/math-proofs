/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210n_subset_count`, Prove2Me theorem 359c8508-caf7-5f94-ab8e-bc3d38082090
  https://prove2.me/theorems/359c8508-caf7-5f94-ab8e-bc3d38082090
Statement by vincentmele, published 2026-12-24 17:22 UTC.
Proof used: accepted submission 9789f083-1ab0-42c8-ad4c-9b6efe550f9e by vincentmele,
  submitted 2026-12-24 17:30 UTC, accepted 2026-12-24 17:31 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210n_subset_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210n_subset_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_subset_count
open Real Filter
open scoped Topology

namespace HigherCarmichael

theorem p210n_subset_count (hGRH : ABCarmichael.GRHStatement) (σ b ε K : ℝ)
    (hσ : 0 < σ) (hb : 0 ≤ b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : σ + b < 1 / 2) (h2 : σ + 3 * b + 3 * ε < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ M : ℕ, 2 ≤ M → Real.log M ≤ K * x ^ σ →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p M) →
        x ^ (1 - b) ≤ (P.card : ℝ) →
        ∃ m : ℕ, x ^ (σ + 2 * b + 2 * ε) ≤ (m : ℝ) ∧ (m : ℝ) ≤ x ^ (σ + 2 * b + 2 * ε) + 1 ∧
          ∃ F : Finset (Finset ℕ), (∀ B ∈ F, B ⊆ P ∧ ∏ p ∈ B, p ≡ 1 [MOD M] ∧
              (1 - ε) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + ε) * m) ∧
            x ^ ((1 - σ - 3 * b - 5 * ε) * m) ≤ (F.card : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_subset_count

end HigherCarmichael
