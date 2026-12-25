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
