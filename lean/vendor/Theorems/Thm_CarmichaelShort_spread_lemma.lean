import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_spread_lemma
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem spread_lemma (X : ℝ) (hX : 16 ≤ X) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X)
    (hR : X / (P'.card * Real.log X) ≤ Real.sqrt X / 48) (ω : ℝ) (hω0 : ω ≠ 0) (hω : |ω| ≤ 40) :
    1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
      ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2 := by
  p2m_close @P2MRelease.sol_CarmichaelShort_spread_lemma

end CarmichaelShort
