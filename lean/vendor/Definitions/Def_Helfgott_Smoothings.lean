/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `Helfgott_Smoothings`, Prove2Me definition c93ee551-83de-46a2-9f9f-0c5be413d419
  https://prove2.me/api/v1/definitions/c93ee551-83de-46a2-9f9f-0c5be413d419
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By raresbuhai, published 2026-10-04 21:07 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-10-04 21:07 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory

namespace Helfgott

noncomputable def mellinConv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), f (t / w) * g w / w

noncomputable def etaOne (t : ℝ) : ℝ :=
  (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ => (2 : ℝ)) t

noncomputable def etaTwo (t : ℝ) : ℝ :=
  if 0 < t then 4 * max (Real.log 2 - |Real.log (2 * t)|) 0 else 0

noncomputable def phi (t : ℝ) : ℝ := t ^ 2 * Real.exp (-(t ^ 2) / 2)

noncomputable def etaStar (t : ℝ) : ℝ := mellinConv etaTwo phi (49 * t)

noncomputable def etaCircle (t : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 2).indicator
    (fun t => t ^ 3 * (2 - t) ^ 3 * Real.exp (-((t - 1) ^ 2) / 2)) t

noncomputable def majorKernel (t : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 2).indicator
    (fun t => t ^ 2 * (2 - t) ^ 3 * Real.exp (t - 1 / 2)) t

noncomputable def bandKernel (H t : ℝ) : ℝ :=
  H / Real.pi * Real.sinc (H * Real.log t)

noncomputable def bandLimitedMajorKernel (H t : ℝ) : ℝ :=
  mellinConv majorKernel (bandKernel H) t

noncomputable def etaPlus (t : ℝ) : ℝ :=
  bandLimitedMajorKernel 200 t * t * Real.exp (-(t ^ 2) / 2)

end Helfgott
