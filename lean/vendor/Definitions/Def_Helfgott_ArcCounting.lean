/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `Helfgott_ArcCounting`, Prove2Me definition d8f281fd-86ea-4bd4-9242-bb2be9fd3b1b
  https://prove2.me/api/v1/definitions/d8f281fd-86ea-4bd4-9242-bb2be9fd3b1b
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By raresbuhai, published 2026-10-04 23:08 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-10-04 23:08 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_Helfgott_Smoothings
import Definitions.Def_Helfgott_WeightedCounting
import Definitions.Def_Helfgott_PrimePowerRemoval
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open MeasureTheory
open scoped BigOperators

namespace Helfgott

noncomputable def coordinatedExpSum (η : ℝ → ℝ) (x : ℝ)
    (α : AddCircle (1 : ℝ)) : ℂ :=
  expSum (fun n => ((ArithmeticFunction.vonMangoldt n*η ((n : ℝ)/x) : ℝ) : ℂ)) α

noncomputable def majorArcs (δ : ℝ) (r : ℕ) (x : ℝ) : Set (AddCircle (1 : ℝ)) :=
  {α | ∃ q a : ℕ, 0 < q ∧ a < q ∧ Nat.Coprime a q ∧
    ((Odd q ∧ q ≤ r ∧
      dist α ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) < δ*r/(2*q*x)) ∨
     (Even q ∧ q ≤ 2*r ∧
      dist α ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) < δ*r/(q*x)))}

noncomputable def ternaryIntegrand (x : ℝ) (N : ℕ)
    (α : AddCircle (1 : ℝ)) : ℂ :=
  coordinatedExpSum etaPlus x α * coordinatedExpSum etaPlus x α *
    coordinatedExpSum etaStar x α * fourier (-(N : ℤ)) α

noncomputable def minorArcMass (x : ℝ) : ℝ :=
  ∫ α in (majorArcs 8 150000 x)ᶜ,
    ‖coordinatedExpSum etaPlus x α‖^2 * ‖coordinatedExpSum etaStar x α‖
      ∂AddCircle.haarAddCircle

noncomputable def goldbachScale (N : ℕ) : ℝ :=
  (N : ℝ)/(2+9/(196*Real.sqrt (2*Real.pi)))

end Helfgott
