/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Erdos5.SieveAux.prod_factors_sum_pow_compMult`, Prove2Me theorem e099db06-ba9a-51d1-9aac-68e5eae96d3b
  https://prove2.me/theorems/e099db06-ba9a-51d1-9aac-68e5eae96d3b
Statement by Rasmus Østergaard, published 2026-12-21 12:38 UTC.
Proof used: accepted submission 21df2c0b-a6bc-45a7-878e-a1437df0279d by Rasmus Østergaard,
  submitted 2026-12-21 12:43 UTC, accepted 2026-12-21 12:43 UTC;
  its module is `vendor/Proofs/Sol_Erdos5_SieveAux_prod_factors_sum_pow_compMult.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-21 12:38 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Erdos5_SieveAux_prod_factors_sum_pow_compMult`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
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
