/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `HughesCSP_PairPlanDefs`, Prove2Me definition a08c46be-7907-5178-8742-c029d46ee67b
  https://prove2.me/api/v1/definitions/a08c46be-7907-5178-8742-c029d46ee67b
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By vincentmele, published 2026-12-21 21:47 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 21:47 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_HughesCSP_Namespaces
import Definitions.Def_HughesCSP_PairDefs
import Mathlib

set_option maxSynthPendingDepth 3

namespace HughesCSP

/-!
# Frozen shared definitions for the decomposition of target P (the paper lines 1011-1024)

Imports the module's frozen `PairDefs` by name. Only definitions and one closed pin proposition
`EnginePairPlan.DefsPins`; no proofs.

Here `A` stands for the paper's `d_0 Y M` and `B` for `N'` (line 928), as in `RootDefs`.

* `ivlLen k A = d0 Y / A^2`: the length of the intervals for `P_2/P_1` (line 1013; the paper's
 `1/(d_0 Y M^2) = d_0 Y/(d_0 Y M)^2`).
* `ivl k A P = ⌊(P_2/P_1)/ivlLen k A⌋`: the index `j` of the interval `I_j = [j ℓ, (j+1) ℓ)` holding
 `P_2/P_1` (line 1013). Lean's `x/0 = 0` makes `ivl = 0` when `P_1 = 0` or `ivlLen = 0`; every statement
 that uses `ivl` assumes `0 < A`, and the box has `P_1 ≥ A`.
* `restr T f`: the restriction of `f` to the states whose position lies in the set `T` (line 1013: `f_j` for
 `T = I_j`, `h_j` for the union of the intervals that can interact with `I_j`).
* `nOver X A B T`: the number `#_T` of states over the positions in `T` (line 1015, `#_j`).
* `trOver X A B T M = ∑_{posA x ∈ T} Re M(x,x)`: the paper's `tr_j` for `M = (𝒜𝒜^*)^R` (line 1013).
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- The interval length `ℓ = d0 Y / A^2` (line 1013). -/
noncomputable def ivlLen (k : Kern) (A : ℝ) : ℝ := k.d0 * k.Y / A ^ 2

/-- The index `j` of the interval `[j ℓ, (j+1) ℓ)` that contains `P_2/P_1` (line 1013). -/
noncomputable def ivl (k : Kern) (A : ℝ) (P : Vec) : ℤ :=
  ⌊((P.2 : ℝ) / (P.1 : ℝ)) / ivlLen k A⌋

open Classical in
/-- The restriction of `f` to the states over the positions in `T` (line 1013). -/
noncomputable def restr {X : Data} {A B : ℝ} (T : Set Vec) (f : AState X A B → ℂ) :
    AState X A B → ℂ :=
  fun x => if posA x ∈ T then f x else 0

open Classical in
/-- `#_T`, the number of states over the positions in `T` (line 1015). -/
noncomputable def nOver (X : Data) (A B : ℝ) (T : Set Vec) : ℕ :=
  (Finset.univ.filter (fun x : AState X A B => posA x ∈ T)).card

open Classical in
/-- `tr_T M = ∑_{posA x ∈ T} Re M(x,x)` (line 1013). -/
noncomputable def trOver (X : Data) (A B : ℝ) (T : Set Vec)
    (M : Matrix (AState X A B) (AState X A B) ℂ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), (M x x).re

end EnginePairPlan

end HughesCSP
