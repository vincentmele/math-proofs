/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_4_3_bombieri_instance`, Prove2Me theorem e6a868cd-9bd6-5d92-9df9-15b1ac0c56d0
  https://prove2.me/theorems/e6a868cd-9bd6-5d92-9df9-15b1ac0c56d0
Statement by vincentmele, published 2026-12-26 20:34 UTC.
Proof used: accepted submission 96a79acc-6153-4cdb-8666-3e6f53b96a85 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:59 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_4_3_bombieri_instance.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:34 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_3_bombieri_instance`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_4_3_bombieri_instance

namespace L2MinusVanishing

theorem lemma_4_3_bombieri_instance (U₁ : ℝ) (hU₁ : 0 < U₁) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → (4 : ℝ) ≤ Real.log x ^ 2 →
      ∑ d ∈ (Finset.range ⌈x ^ (1 / 2 : ℝ) / (4 * Real.log x ^ C₁)⌉₊).filter
          (fun d : ℕ => (d : ℝ) < x ^ (1 / 2 : ℝ) / (4 * Real.log x ^ C₁) ∧ Squarefree d),
          (2 : ℝ) ^ d.primeFactors.card * Ebv x (d * 4) ≤
        K * x / ((Nat.totient 4 : ℝ) * Real.log x ^ U₁) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_3_bombieri_instance

end L2MinusVanishing
