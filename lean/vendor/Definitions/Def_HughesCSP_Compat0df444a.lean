/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_Compat0df444a`, Prove2Me definition b01b8543-ff29-529a-8691-2713e9e21c4c
  https://prove2.me/api/v1/definitions/b01b8543-ff29-529a-8691-2713e9e21c4c
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:40 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-! ### Lean core: renamed `if_pos` / `if_neg` / `dif_pos` / `dif_neg` -/

universe u

theorem ite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} :
    (ite c t e) = t := if_pos hc

/-! ### Big operators: names renamed between the two Mathlib versions.

In 56a0058 the ordered-monoid lemmas lost their prime (`Finset.prod_le_prod'` became
`Finset.prod_le_prod`) and the ordered-semiring lemmas gained a subscript zero
(`Finset.prod_le_prod` became `Finset.prod_le_prod₀`).  The unprimed names cannot be shimmed here
(they exist in 0df444a with the other meaning), so call sites of the monoid versions were edited
(see PORTING.md); the `₀` names and the genuinely new names are provided below. -/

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

/-! ### Analysis: Fourier decay -/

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

/-! ### Linear algebra: cardinality of `SL_n` over a finite field -/

end HughesCSP

section

open HughesCSP

universe u

namespace Matrix

namespace SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- `Matrix.SpecialLinearGroup` is isomorphic to `GeneralLinearGroup.det.ker`. -/
@[simps]
def toGLKerEquiv : SpecialLinearGroup n R ≃* (GeneralLinearGroup.det : GL n R →* Rˣ).ker where
  toFun g := ⟨toGL g, coeToGL_det g⟩
  invFun A := ⟨A.val.val, by simpa using congrArg Units.val A.2⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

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
