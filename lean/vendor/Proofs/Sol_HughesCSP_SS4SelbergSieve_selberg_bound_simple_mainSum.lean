/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.SS4SelbergSieve.selberg_bound_simple_mainSum`, Prove2Me theorem e7d0d5f3-5a3b-5295-a540-b78610ebb298
  https://prove2.me/theorems/e7d0d5f3-5a3b-5295-a540-b78610ebb298
Submission 878ac68a-aa41-4645-a867-a771ad185faf by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC.
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_SS4SelbergSieve_selberg_bound_simple_mainSum`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4Selberg
import Theorems.Thm_HughesCSP_SS4SelbergSieve_selbergWeights_diagonalisation
import Theorems.Thm_HughesCSP_Sieve_lambdaSquared_mainSum_eq_diag_quad_form
import Aesop.Frontend.Command
import Mathlib

set_option maxSynthPendingDepth 3

-- from SS4SieveLemmas.lean
namespace HughesCSP

noncomputable section

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat Aux

namespace Sieve

variable (s : Sieve)

local notation3 "ν" => Sieve.nu s

local notation3 "P" => Sieve.prodPrimes s

local notation3 "a" => Sieve.weights s

local notation3 "X" => Sieve.totalMass s

local notation3 "A" => Sieve.support s

local notation3 "𝒜" => Sieve.multSum s

local notation3 "R" => Sieve.rem s

open scoped ArithmeticFunction

local notation3 "g" => Sieve.selbergTerms s

section SieveLemmas

private theorem squarefree_of_mem_divisors_prodPrimes {d : ℕ} (hd : d ∈ divisors P) : Squarefree d := by
  simp only [Nat.mem_divisors] at hd
  exact Squarefree.squarefree_of_dvd hd.left s.prodPrimes_squarefree

local notation "δ" => delta

end SieveLemmas

section LambdaSquared

end LambdaSquared

end Sieve

end

end HughesCSP

-- from SS4Selberg.lean
namespace HughesCSP

noncomputable section

open scoped BigOperators Sieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat Sieve.UpperBoundSieve ArithmeticFunction Sieve

namespace SS4SelbergSieve

variable (s : SS4SelbergSieve)

local notation3 "ν" => Sieve.nu (toSieve s)

local notation3 "P" => Sieve.prodPrimes (toSieve s)

local notation3 "a" => Sieve.weights (toSieve s)

local notation3 "X" => Sieve.totalMass (toSieve s)

local notation3 "R" => Sieve.rem (toSieve s)

local notation3 "g" => Sieve.selbergTerms (toSieve s)

local notation3 "y" => SS4SelbergSieve.level s

local notation3 "hy" => SS4SelbergSieve.one_le_level s

local notation3 "S" => SS4SelbergSieve.selbergBoundingSum s

local notation3 "γ" => SS4SelbergSieve.selbergWeights s

local notation3 "μ⁺" => SS4SelbergSieve.selbergMuPlus s

private theorem mainSum_eq_diag_quad_form :
    s.mainSum μ⁺ =
      ∑ l ∈ divisors P,
        1 / g l *
          (HPow.hPow ((∑ d ∈ divisors P, if l ∣ d then ν d * γ d else 0)) 2) :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

private theorem selberg_bound_simple_mainSum_hcsp_sol :
    s.mainSum μ⁺ = S⁻¹ :=
  by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors P, (if (HPow.hPow l 2) ≤ y then g l *  (HPow.hPow ((S⁻¹)) 2) else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow, mul_ite_zero]
    · apply if_congr Iff.rfl _ rfl
      trans (1 / g l * g l * g l * (HPow.hPow ((μ l : ℝ)) 2)  * (HPow.hPow ((S⁻¹)) 2))
      · ring
      norm_cast
      rw [moebius_sq_eq_one_of_squarefree <| s.squarefree_of_mem_divisors_prodPrimes hl]
      simp_all
    · linarith
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc]
  have hS : (∑ l ∈ divisors P, if ↑((HPow.hPow l 2)) ≤ y then g l else 0) ≠ 0 := by
    simpa [selbergBoundingSum] using s.selbergBoundingSum_ne_zero
  rw [mul_inv_cancel₀ hS, one_mul]

end SS4SelbergSieve
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_SS4SelbergSieve_selberg_bound_simple_mainSum : type_of% @HughesCSP.SS4SelbergSieve.selberg_bound_simple_mainSum_hcsp_sol := @HughesCSP.SS4SelbergSieve.selberg_bound_simple_mainSum_hcsp_sol
