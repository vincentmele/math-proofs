/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.Sieve.nu_eq_conv_one_div_selbergTerms`, Prove2Me theorem 7789cc5e-2af2-5334-912d-592a871e1369
  https://prove2.me/theorems/7789cc5e-2af2-5334-912d-592a871e1369
Submission d7229594-9f4a-47a5-b37a-13355ff065eb by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC.
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_Sieve_nu_eq_conv_one_div_selbergTerms`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4SieveLemmas
import Theorems.Thm_HughesCSP_Sieve_one_div_selbergTerms_eq_conv_moebius_nu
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

local notation "δ" => delta

private theorem nu_eq_conv_one_div_selbergTerms_hcsp_sol (d : ℕ) (hdP : d ∣ P) :
    (ν d)⁻¹ = ∑ l ∈ divisors P, if l ∣ d then 1 / g l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d :=
    Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on _ (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * (ν y)⁻¹) (n:=l)]
  apply symm
  exact s.one_div_selbergTerms_eq_conv_moebius_nu l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| s.nu_pos_of_dvd_prodPrimes hlP)

end SieveLemmas
end Sieve
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_Sieve_nu_eq_conv_one_div_selbergTerms : type_of% @HughesCSP.Sieve.nu_eq_conv_one_div_selbergTerms_hcsp_sol := @HughesCSP.Sieve.nu_eq_conv_one_div_selbergTerms_hcsp_sol
