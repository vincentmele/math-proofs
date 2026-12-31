/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HughesCSP.Aux.moebius_inv_dvd_lower_bound`, Prove2Me theorem 201326d1-6db4-559b-acdb-f072af1ddc13
  https://prove2.me/theorems/201326d1-6db4-559b-acdb-f072af1ddc13
Submission 42a8fa2d-824f-4305-bef0-178780e22a1f by vincentmele,
  submitted 2026-12-21 22:10 UTC, accepted 2026-12-21 22:11 UTC.
Statement by vincentmele, published 2026-12-21 22:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-21 22:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HughesCSP_Aux_moebius_inv_dvd_lower_bound`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_SS4AuxResults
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

-- from SS4AuxResults.lean
namespace HughesCSP

noncomputable section

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace Aux

private theorem moebius_inv_dvd_lower_bound_hcsp_sol (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero <| Squarefree.ne_zero hm
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on {n | Squarefree n}
    (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]--
  by_cases hl : l ∣ m
  · rw [ite_eq_left hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [ite_eq_left rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime, hmul]
      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw[ite_eq_right <| hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · simp_all

end Aux
end

end HughesCSP

theorem _root_.P2MRelease.sol_HughesCSP_Aux_moebius_inv_dvd_lower_bound : type_of% @HughesCSP.Aux.moebius_inv_dvd_lower_bound_hcsp_sol := @HughesCSP.Aux.moebius_inv_dvd_lower_bound_hcsp_sol
