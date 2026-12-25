import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_korselt_lemma
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem korselt_lemma (n : ℕ) (hsq : Squarefree n) (h1 : 1 < n) (hnp : ¬ n.Prime)
    (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) : IsCarmichael n := by
  p2m_close @P2MRelease.sol_CarmichaelShort_korselt_lemma

end CarmichaelShort
