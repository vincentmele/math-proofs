import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
open Real Filter
open scoped Topology
open Polynomial

namespace HigherCarmichael

theorem frobenius_congruence (n r f : ℕ) (hsq : Squarefree n) (hr : 0 < r) (hcop : n.Coprime r)
    (h : ∀ p ∈ n.primeFactors, r ∣ p ^ f - 1 ∧ (p ^ f - 1) ∣ (n - p)) (a : ℤ) :
    ((X : (ZMod n)[X]) ^ r - 1) ∣ (X + C (a : ZMod n)) ^ n - (X ^ n + C (a : ZMod n)) := by sorry

end HigherCarmichael
