/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.SS4SelbergSieve.selbergWeights_eq_zero`, Prove2Me theorem e4a4f057-bddf-5872-a084-5baa0b81e849
  https://prove2.me/theorems/e4a4f057-bddf-5872-a084-5baa0b81e849
Submission 21a4f191-d137-470d-b192-ecb19fb4e5af by vincentmele,
  submitted 2026-12-21 22:55 UTC, accepted 2026-12-21 22:56 UTC.
Statement by vincentmele, published 2026-12-21 22:41 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:56 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_SS4SelbergSieve_selbergWeights_eq_zero`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4Selberg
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

private theorem selbergWeights_eq_zero_hcsp_sol (d : ℕ) (hd : ¬(HPow.hPow d 2) ≤ y) :
    γ d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => ite_eq_right ?_
    intro hyp
    have : ((HPow.hPow d 2):ℝ) ≤ (HPow.hPow ((d*m)) 2) := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

end SS4SelbergSieve
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_SS4SelbergSieve_selbergWeights_eq_zero : type_of% @HughesCSP.SS4SelbergSieve.selbergWeights_eq_zero_hcsp_sol := @HughesCSP.SS4SelbergSieve.selbergWeights_eq_zero_hcsp_sol
