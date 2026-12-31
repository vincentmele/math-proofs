/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.Sieve.conv_selbergTerms_eq_selbergTerms_mul_nu`, Prove2Me theorem b74eaa03-21bb-5ef3-9af8-2aa022588aae
  https://prove2.me/theorems/b74eaa03-21bb-5ef3-9af8-2aa022588aae
Submission 37a4897e-bb3d-48ba-ab9c-359163e86309 by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC.
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_Sieve_conv_selbergTerms_eq_selbergTerms_mul_nu`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4SieveLemmas
import Theorems.Thm_HughesCSP_Sieve_nu_eq_conv_one_div_selbergTerms
import Aesop.Frontend.Command
import Mathlib

set_option maxSynthPendingDepth 3

-- from SS4AuxResults.lean
namespace HughesCSP

noncomputable section

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace Aux

private theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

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

private theorem conv_selbergTerms_eq_selbergTerms_mul_nu_hcsp_sol {d : ℕ} (hd : d ∣ P) :
    (∑ l ∈ divisors P, if l ∣ d then g l else 0) = g d * (ν d)⁻¹ := by
  calc
    (∑ l ∈ divisors P, if l ∣ d then g l else 0) =
        ∑ l ∈ divisors P, if l ∣ d then g (d / l) else 0 := by
      rw [← sum_over_dvd_ite s.prodPrimes_ne_zero hd]
      rw [← Nat.sum_divisorsAntidiagonal fun x _ => g x]
      rw [Nat.sum_divisorsAntidiagonal' fun x _ => g x]
      rw [sum_over_dvd_ite s.prodPrimes_ne_zero hd]
    _ = g d * ∑ l ∈ divisors P, if l ∣ d then 1 / g l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl)
      intro h
      rw [← div_mult_of_dvd_squarefree g s.selbergTerms_mult d l]
      · ring
      · exact h
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt
        rw [mem_divisors] at hl
        apply selbergTerms_pos
        exact hl.left
    _ = g d * (ν d)⁻¹ := by rw [← s.nu_eq_conv_one_div_selbergTerms d hd]

end SieveLemmas
end Sieve
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_Sieve_conv_selbergTerms_eq_selbergTerms_mul_nu : type_of% @HughesCSP.Sieve.conv_selbergTerms_eq_selbergTerms_mul_nu_hcsp_sol := @HughesCSP.Sieve.conv_selbergTerms_eq_selbergTerms_mul_nu_hcsp_sol
