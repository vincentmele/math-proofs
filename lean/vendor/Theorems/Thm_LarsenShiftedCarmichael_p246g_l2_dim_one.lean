/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246g_l2_dim_one`, Prove2Me theorem 24b9c6ad-907d-5bd3-a2a4-5fc5563f11b6
  https://prove2.me/theorems/24b9c6ad-907d-5bd3-a2a4-5fc5563f11b6
Statement by vincentmele, published 2026-12-29 17:41 UTC.
Proof used: accepted submission 8f1ddd84-0ad5-42cf-8f64-94c78c6187ba by vincentmele,
  submitted 2026-12-29 17:48 UTC, accepted 2026-12-29 17:51 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246g_l2_dim_one.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 17:41 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_dim_one`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import Theorems.Thm_MertensTheorems_mertens_second
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246g_l2_dim_one

namespace LarsenShiftedCarmichael

theorem p246g_l2_dim_one : ∃ K : ℝ, 2 ≤ K ∧ ∀ S : BoundingSieve,
    (∀ p : ℕ, p.Prime → p ∣ S.prodPrimes →
      S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2) →
    MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246g_l2_dim_one

end LarsenShiftedCarmichael
