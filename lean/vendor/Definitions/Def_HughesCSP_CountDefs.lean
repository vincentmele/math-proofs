/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_CountDefs`, Prove2Me definition c4029cc0-2861-51cb-9aab-1f356e1552c8
  https://prove2.me/api/v1/definitions/c4029cc0-2861-51cb-9aab-1f356e1552c8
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

/-!
Shared arithmetic definitions for Dirty, the paper line 650.
`PositionSet` has exactly the stated position hypotheses. `CompanionChoice`
records a chosen determinant-one companion separately. All ratios are real
numbers, not elements of R/Z. This module contains definitions, not proofs.
-/

end HughesCSP

section

open HughesCSP

namespace Count

abbrev Vec : Type := ℤ × ℤ

def e1 : Vec := (1, 0)

/-- The determinant of the two column vectors. -/
def det (z w : Vec) : ℤ := z.1 * w.2 - z.2 * w.1

/-- Primitivity includes vectors with negative coordinates. -/
def Primitive (z : Vec) : Prop := Int.gcd z.1 z.2 = 1

noncomputable def tau (rho : ℝ) (z : Vec) : ℝ :=
  (z.1 : ℝ) - rho * (z.2 : ℝ)

/-- Exactly the position assumptions on line 650; nonvanishing is not a field. -/
structure PositionSet (rho : ℝ) where
  points : Finset Vec
  primitive : ∀ z ∈ points, Primitive z
  root_mem : e1 ∈ points
  ratio_bounds : ∀ z ∈ points, ∀ z' ∈ points,
    (1 : ℝ) / 16 ≤ tau rho z' / tau rho z ∧
      tau rho z' / tau rho z ≤ 16

/-- The finite type of actual integer-vector positions. -/
abbrev PositionSet.Pos {rho : ℝ} (P : PositionSet rho) : Type :=
  {z : Vec // z ∈ P.points}

/-- The choice allowed on line 650, separate from the position assumptions. -/
structure CompanionChoice {rho : ℝ} (P : PositionSet rho) where
  w : P.Pos → Vec
  det_one : ∀ z : P.Pos, det z.val (w z) = 1

def w_z {rho : ℝ} {P : PositionSet rho}
    (W : CompanionChoice P) (z : P.Pos) : Vec := W.w z

/-- The real lift associated to an arbitrary companion `w`. -/
noncomputable def r (rho : ℝ) (z w : Vec) : ℝ :=
  tau rho w / tau rho z

/-- The real lift for the chosen family of companions. -/
noncomputable def r_z {rho : ℝ} {P : PositionSet rho}
    (W : CompanionChoice P) (z : P.Pos) : ℝ :=
  r rho z.val (w_z W z)

/-- The exact finite determinant fibre in (eq:count). -/
def detFiber {rho : ℝ} (P : PositionSet rho) (z : Vec) (j : ℤ) : Finset Vec :=
  P.points.filter (fun z' => det z z' = j)

end Count

end

namespace HughesCSP

end HughesCSP
