/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246n_eu_product`, Prove2Me theorem 4c9db894-9df7-5669-a626-4bdfb85a396d
  https://prove2.me/theorems/4c9db894-9df7-5669-a626-4bdfb85a396d
Statement by vincentmele, published 2026-12-30 05:24 UTC.
Proof used: accepted submission d20ce9fa-d140-4292-ad1b-6e0b1222ee01 by vincentmele,
  submitted 2026-12-30 05:27 UTC, accepted 2026-12-30 05:29 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246n_eu_product.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 05:24 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_product`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246n_eu_product

namespace LarsenShiftedCarmichael

theorem p246n_eu_product (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg1 : g 1 = 1)
    (hmul : ∀ m n, m.Coprime n → g (m * n) = g m * g n) (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, g e ≤
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, ∑ k ∈ Finset.range (N + 1), g (p ^ k) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246n_eu_product

end LarsenShiftedCarmichael
