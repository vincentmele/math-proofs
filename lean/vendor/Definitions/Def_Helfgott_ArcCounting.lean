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
