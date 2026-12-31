/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LinearSetReconciliation327.Main.lemma_4_1`, Prove2Me theorem 64616e85-2370-4fb9-b86c-79425af7645d
  https://prove2.me/theorems/64616e85-2370-4fb9-b86c-79425af7645d
Statement by mikedeng1, published 2026-11-08 10:30 UTC.
Proof used: accepted submission 7ca3ab3a-acab-4d98-8780-8e8a9cc0cb16 by djwj233,
  submitted 2026-11-15 12:49 UTC, accepted 2026-11-15 12:51 UTC;
  its module is `vendor/Proofs/Sol_LinearSetReconciliation327_Main_lemma_4_1.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-11-08 10:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LinearSetReconciliation327_Main_lemma_4_1`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_LinearSetReconciliation327_Main_Basic
import P2MRelease.Close
import Proofs.Sol_LinearSetReconciliation327_Main_lemma_4_1

open scoped ENNReal
open Finset

namespace LinearSetReconciliation327.Main

open Classical in
/-- Lemma 4.1 (Chernoff bound for hypergeometric random variables), PDF p.16 (printed p.15). `S` is
uniform among the `K`-subsets of `[N]`. -/
theorem lemma_4_1 (N K : ℕ) (hK : K ≤ N) (I : Finset (Fin N))
    (hμ : 0 < (K : ℝ) * I.card / N) :
    let μ : ℝ := (K : ℝ) * I.card / N
    let Pr : (Finset (Fin N) → Prop) → ℝ := fun E =>
      (((powersetCard K (univ : Finset (Fin N))).filter E).card : ℝ) /
        ((powersetCard K (univ : Finset (Fin N))).card : ℝ)
    (∀ t : ℝ, 0 ≤ t →
      Pr (fun S => μ + t ≤ ((S ∩ I).card : ℝ)) ≤ Real.exp (-(t ^ 2 / (2 * (μ + t))))) ∧
    (∀ k : ℝ, 2 * μ ≤ k → Pr (fun S => k ≤ ((S ∩ I).card : ℝ)) ≤ Real.exp (-(k / 8))) := by p2m_close @P2MRelease.sol_LinearSetReconciliation327_Main_lemma_4_1

end LinearSetReconciliation327.Main
