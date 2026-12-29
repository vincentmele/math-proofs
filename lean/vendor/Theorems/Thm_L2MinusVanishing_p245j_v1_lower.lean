/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245j_v1_lower`, Prove2Me theorem 6f731b2f-2a47-5c46-8217-da82327951a6
  https://prove2.me/theorems/6f731b2f-2a47-5c46-8217-da82327951a6
Statement by vincentmele, published 2026-12-27 03:31 UTC.
Proof used: accepted submission 5592ea27-e245-4e00-9e6c-6f46360678dd by vincentmele,
  submitted 2026-12-27 03:31 UTC, accepted 2026-12-27 03:34 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245j_v1_lower.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_v1_lower`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_5_1_family_qmP
import Theorems.Thm_L2MinusVanishing_p245j_pcount
import Theorems.Thm_L2MinusVanishing_p245j_crt_class
import Theorems.Thm_L2MinusVanishing_p245j_qw_bounds
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245j_v1_lower

namespace L2MinusVanishing

open Classical in
theorem p245j_v1_lower :
    ∃ w₁ x₁ : ℝ, ∀ x w : ℝ, x₁ ≤ x → w₁ ≤ w → w ≤ Lx x → Real.log (Pw w : ℝ) ≤ Lx x / 2 →
      x / (4 * (qw w : ℝ) * (Nat.totient (Mw w) : ℝ) * Real.log x) *
          ∑ m ∈ (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter
            (fun m : ℕ => m ∈ genBy (PwSet w) ∧ m % 4 = 1), (1 : ℝ) / m ≤ (V1count x : ℝ) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_v1_lower

end L2MinusVanishing
