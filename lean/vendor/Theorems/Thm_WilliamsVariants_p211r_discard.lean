/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.p211r_discard`, Prove2Me theorem 18ffb889-74ad-5c87-b80b-8adcca6ff46f
  https://prove2.me/theorems/18ffb889-74ad-5c87-b80b-8adcca6ff46f
Statement by vincentmele, published 2026-12-24 18:48 UTC.
Proof used: accepted submission 18108326-57a6-4534-9640-590ab30c92bd by vincentmele,
  submitted 2026-12-24 18:51 UTC, accepted 2026-12-24 18:54 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_p211r_discard.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 18:48 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_p211r_discard`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211r_discard

namespace WilliamsVariants

theorem p211r_discard {C X : ℝ} (d : ShuniaWilliams.AssemblyData C X) (H : Finset ℕ) (hH : H ⊆ d.pool) :
    ∃ (Rfree : Finset ℕ) (R : ℕ → Finset (Finset ℕ × Finset ℕ)) (Tcorr : Finset ℕ),
      Rfree ⊆ H ∧ (∀ j < d.corr.length, R j ⊆ d.pairs j) ∧ Tcorr ⊆ d.corr.toFinset ∧
      ((H \ Rfree).card : ℝ) < X ^ (0.6 : ℝ) ∧
      (∀ j < d.corr.length, ((d.pairs j \ R j).card : ℝ) < X ^ (0.6 : ℝ)) ∧
      (∏ r ∈ Tcorr, (r : ZMod (d.p₀ ^ 2 - 1))) * (∏ f ∈ Rfree, (f : ZMod (d.p₀ ^ 2 - 1))) *
        ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j, ∏ r ∈ uv.2, (r : ZMod (d.p₀ ^ 2 - 1)) = 1 := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211r_discard

end WilliamsVariants
