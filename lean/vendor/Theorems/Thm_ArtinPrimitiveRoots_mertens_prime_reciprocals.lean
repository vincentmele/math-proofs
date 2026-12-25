import Mathlib
import P2MRelease.Close
import Proofs.Sol_ArtinPrimitiveRoots_mertens_prime_reciprocals

namespace ArtinPrimitiveRoots

open Real Filter Topology

theorem mertens_prime_reciprocals (α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun x : ℝ => ∑ p ∈ (Finset.range (⌊x ^ β⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ x ^ α < p), (1 : ℝ) / p) atTop (𝓝 (log (β / α))) := by
  p2m_close @P2MRelease.sol_ArtinPrimitiveRoots_mertens_prime_reciprocals

end ArtinPrimitiveRoots
