/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.SS4SelbergSieve.selberg_bound_muPlus`, Prove2Me theorem efdb7646-5ebb-5752-bdfb-eabb4e1bfa70
  https://prove2.me/theorems/efdb7646-5ebb-5752-bdfb-eabb4e1bfa70
Submission 839fe658-05bf-4a52-ab02-ef1583693248 by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC.
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_SS4SelbergSieve_selberg_bound_muPlus`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4Selberg
import Theorems.Thm_HughesCSP_SS4SelbergSieve_selberg_bound_weights
import Aesop.Frontend.Command
import Mathlib

set_option maxSynthPendingDepth 3

-- from Compat0df444a.lean
namespace HughesCSP

universe u

private theorem ite_eq_right {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort u} {t e : α} :
    (ite c t e) = e := if_neg hnc

end HughesCSP

section

open HughesCSP

universe u

namespace Finset

variable {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
  {f g : ι → R} {s t : Finset ι}

end Finset

end

namespace HughesCSP

universe u

end HughesCSP

section

open HughesCSP

universe u

namespace Finset

variable {ι α N : Type*} [CommMonoid N] [PartialOrder N] [MulLeftMono N] {f : ι → N}
  {s : Finset ι}

end Finset

end

namespace HughesCSP

universe u

end HughesCSP

section

open HughesCSP

universe u

namespace Real

open MeasureTheory

open scoped FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end Real

end

namespace HughesCSP

universe u

end HughesCSP

section

open HughesCSP

universe u

namespace Matrix

namespace SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

end SpecialLinearGroup

section SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {R : Type*} [CommRing R]

end SpecialLinearGroup

section field

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

local notation "q" => Fintype.card 𝔽

variable (n : ℕ)

end field

end Matrix

end

namespace HughesCSP

universe u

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

private theorem selberg_bound_muPlus_hcsp_sol (n : ℕ) (hn : n ∈ divisors P) :
    |μ⁺ n| ≤ (HPow.hPow ((3:ℝ)) (ω n)) := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then γ d1 * γ d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then γ d1 * γ d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then γ d1 * γ d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (HPow.hPow ((3:ℕ)) (ω n)) := ?_
    _ = (HPow.hPow ((3:ℝ)) (ω n)) := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [ite_eq_left h, ite_eq_left h]
      exact (mul_le_of_le_one_left (abs_nonneg <| γ d2) (s.selberg_bound_weights d1)).trans
        (s.selberg_bound_weights d2)
    · rw [ite_eq_right h, ite_eq_right h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, nsmul_one]
  · rw [← Nat.card_pair_lcm_eq (s.squarefree_of_mem_divisors_prodPrimes hn)]
    congr; ext; rw[eq_comm]
  norm_num

end SS4SelbergSieve
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_SS4SelbergSieve_selberg_bound_muPlus : type_of% @HughesCSP.SS4SelbergSieve.selberg_bound_muPlus_hcsp_sol := @HughesCSP.SS4SelbergSieve.selberg_bound_muPlus_hcsp_sol
