import Definitions.Def_Sieve_SelbergBounds_defs
import Definitions.Def_E5_SieveAux
import P2MRelease.Close
import Proofs.Sol_Erdos5_SieveAux_prod_factors_sum_pow_compMult

set_option lang.lemmaCmd true
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
open BoundingSieve SelbergSieve Sieve
open Erdos5
open Erdos5.SieveAux


theorem Erdos5.SieveAux.prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : Sieve.CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by p2m_close @P2MRelease.sol_Erdos5_SieveAux_prod_factors_sum_pow_compMult
