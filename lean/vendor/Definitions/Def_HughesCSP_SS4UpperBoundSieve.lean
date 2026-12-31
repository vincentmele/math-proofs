/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_SS4UpperBoundSieve`, Prove2Me definition c0439aa6-b8d9-50bf-8bb7-ce4270527318
  https://prove2.me/api/v1/definitions/c0439aa6-b8d9-50bf-8bb7-ce4270527318
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:40 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:40 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# LeanPool.SelbergSieve4.UpperBoundSieve
-/

open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.omega

namespace Sieve

/-- A real-valued divisor weight majorizing the delta function at `1`. -/
def UpperMoebius (μ_plus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (if n=1 then 1 else 0) ≤ ∑ d ∈ n.divisors, μ_plus d

/-- Upper-bound sieve weights with their majorization property. -/
structure UpperBoundSieve where mk ::
  /-- Upper-bound Moebius weight. -/
  μPlus : ℕ → ℝ
  hμPlus : UpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

/-- A real-valued divisor weight minorizing the delta function at `1`. -/
def LowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

/-- Lower-bound sieve weights with their minorization property. -/
structure LowerBoundSieve where mk ::
  /-- Lower-bound Moebius weight. -/
  μMinus : ℕ → ℝ
  hμMinus : LowerMoebius μMinus

instance lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end Sieve

end HughesCSP
