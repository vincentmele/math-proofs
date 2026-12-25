import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211r_rows

namespace WilliamsVariants

theorem p211r_rows {C X : ℝ} (d : ShuniaWilliams.AssemblyData C X) (Rfree : Finset ℕ)
    (R : ℕ → Finset (Finset ℕ × Finset ℕ)) (Tcorr : Finset ℕ)
    (hRf : Rfree ⊆ d.pool) (hR : ∀ j < d.corr.length, R j ⊆ d.pairs j)
    (hTc : Tcorr ⊆ d.corr.toFinset)
    (hcard : ∀ j < d.corr.length, ((d.pairs j \ R j).card : ℝ) ≤ X ^ (0.6 : ℝ))
    (hM : (∏ r ∈ Tcorr, (r : ZMod (d.p₀ ^ 2 - 1))) * (∏ f ∈ Rfree, (f : ZMod (d.p₀ ^ 2 - 1))) *
      ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j, ∏ r ∈ uv.2, (r : ZMod (d.p₀ ^ 2 - 1)) = 1) :
    ∃ T : ℕ → Finset (Finset ℕ × Finset ℕ), ∀ w : ℕ,
      w = (∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
        ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j,
          ∏ r ∈ (if uv ∈ T j then uv.1 else uv.2), r →
      (w : ZMod (d.p₀ ^ 2 - 1)) = 1 ∧
        ∀ (j : ℕ) (hj : j < d.corr.length), (w : ZMod (d.q (d.corr.get ⟨j, hj⟩))) = 1 := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211r_rows

end WilliamsVariants
