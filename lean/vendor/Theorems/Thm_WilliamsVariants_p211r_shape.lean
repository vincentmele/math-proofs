import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_WilliamsVariants
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211r_shape

namespace WilliamsVariants

theorem p211r_shape {C X : ℝ} (hC : 0 < C) (d : ShuniaWilliams.AssemblyData C X)
    (H Rfree Tcorr : Finset ℕ) (R T : ℕ → Finset (Finset ℕ × Finset ℕ))
    (hH : H ⊆ d.pool) (hHcard : (H.card : ℝ) ≤ X ^ 3) (hRf : Rfree ⊆ H)
    (hR : ∀ j < d.corr.length, R j ⊆ d.pairs j) (hTc : Tcorr ⊆ d.corr.toFinset)
    (h2 : 2 ≤ Rfree.card) (w : ℕ)
    (hw : w = (∏ r ∈ Tcorr, r) * (∏ f ∈ Rfree, f) *
      ∏ j ∈ Finset.range d.corr.length, ∏ uv ∈ R j,
        ∏ r ∈ (if uv ∈ T j then uv.1 else uv.2), r)
    (hM : (w : ZMod (d.p₀ ^ 2 - 1)) = 1)
    (hq : ∀ (j : ℕ) (hj : j < d.corr.length), (w : ZMod (d.q (d.corr.get ⟨j, hj⟩))) = 1) :
    IsRigidOrderTwo w ∧ (∀ p ∈ w.primeFactors, p % 24 = 11) ∧
      Real.log w ≤ 2 * C * X ^ 3 * Real.log X ∧ w.primeFactors ∩ d.pool = Rfree := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211r_shape

end WilliamsVariants
