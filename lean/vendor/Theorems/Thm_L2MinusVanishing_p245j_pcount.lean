/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.p245j_pcount`, Prove2Me theorem 5c48379d-8142-538b-a2f7-c1a9dbd7a206
  https://prove2.me/theorems/5c48379d-8142-538b-a2f7-c1a9dbd7a206
Statement by vincentmele, published 2026-12-27 03:20 UTC.
Proof used: accepted submission 7c719b8b-b18a-48a7-9901-a07a227007c9 by vincentmele,
  submitted 2026-12-27 03:21 UTC, accepted 2026-12-27 03:22 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_p245j_pcount.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 03:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_pcount`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_p245j_pcount

namespace L2MinusVanishing

theorem p245j_pcount :
    ∃ x₁ : ℝ, ∀ (x Y : ℝ) (M c : ℕ), x₁ ≤ x → 1 ≤ M → (M : ℝ) ≤ Real.log x → Nat.Coprime c M →
      x ^ (3 / 5 : ℝ) ≤ Y → Y ≤ x →
        Y / (4 * (Nat.totient M : ℝ) * Real.log x) ≤
          (((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun P : ℕ => P.Prime ∧ Real.sqrt x < P ∧ P ≡ c [MOD M])).card : ℝ) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_p245j_pcount

end L2MinusVanishing
