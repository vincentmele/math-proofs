/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.Sieve.one_div_selbergTerms_eq_conv_moebius_nu`, Prove2Me theorem 308dff17-1f56-5aec-b3a7-dbbc2278d5ee
  https://prove2.me/theorems/308dff17-1f56-5aec-b3a7-dbbc2278d5ee
Submission 2e1659c1-10f6-4a83-9e4c-e38312fba206 by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:55 UTC.
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_Sieve_one_div_selbergTerms_eq_conv_moebius_nu`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4SieveLemmas
import Aesop.Frontend.Command
import Mathlib

set_option maxSynthPendingDepth 3

-- from SS4AuxResults.lean
namespace HughesCSP

noncomputable section

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace Aux

private theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ)
    (h_mult : IsMultiplicative f) {m n : ℕ}
    (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul, h_mult.map_mul_of_coprime
    (coprime_of_squarefree_mul h_sq), h_zero]

private theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l)
    (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl

end Aux

end

end HughesCSP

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

local notation "δ" => delta

private theorem one_div_selbergTerms_eq_conv_moebius_nu_hcsp_sol (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : ν l ≠ 0) : 1 / g l = ∑ d ∈ l.divisors, (μ <| l / d) * (ν d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, mul_inv, inv_inv, Finset.prod_inv_distrib]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * (ν e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * (ν e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree ν s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  · revert hnu_nonzero; contrapose!
    exact multiplicative_zero_of_zero_dvd ν s.nu_mult hl hd_dvd

end SieveLemmas
end Sieve
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_Sieve_one_div_selbergTerms_eq_conv_moebius_nu : type_of% @HughesCSP.Sieve.one_div_selbergTerms_eq_conv_moebius_nu_hcsp_sol := @HughesCSP.Sieve.one_div_selbergTerms_eq_conv_moebius_nu_hcsp_sol
