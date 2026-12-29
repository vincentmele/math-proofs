/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `Helfgott_MinorTotalNumerics`, Prove2Me definition 7a59bd40-6063-5073-ad62-35f2a89a67ce
  https://prove2.me/api/v1/definitions/7a59bd40-6063-5073-ad62-35f2a89a67ce
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Barry_Wu, published 2026-12-05 09:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-05 09:03 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib

/-!
# Numerical machinery for the minor-arc assembly (book normalisation)

Closed forms of the assembly functional `Mexpr` and its ingredients, transcribed from
calr3/ternary-goldbach `MinorArcs/MinorTotal.lean`, `MinorArcs/LinftyLevels.lean`,
`MinorArcs/GBound.lean`, `MinorArcs/PointwiseBound.lean`, `MinorArcs/LargeSievePrimes.lean`.
-/

namespace Helfgott

noncomputable def cEbook : ℝ := 1.33258

noncomputable def Frbook (r : ℝ) : ℝ :=
  Real.exp 0.5772156649015328606065120900824024 * Real.log (Real.log r) +
    2.50637 / Real.log (Real.log r)

noncomputable def Lgbook (t : ℝ) : ℝ :=
  Frbook (t / 2) * (13 / 4 * Real.log t + 7.82) + 13.66 * Real.log t + 37.55

noncomputable def Rbook (x t : ℝ) : ℝ :=
  0.27125 * Real.log (1 + Real.log (4 * t) /
    (2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))) + 0.41415

noncomputable def gxbook (x r : ℝ) : ℝ :=
  ((Rbook x (2 * r) * Real.log (2 * r) + 0.8764) * √(Frbook r) + 2.511) / √(2 * r) +
    Lgbook (2 * r) / r + 3.8 * x ^ (-1 / 6 : ℝ)

noncomputable def hfunbook (z : ℝ) : ℝ :=
  0.276 * z ^ (-1 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) + 1234 * z ^ (-1 / 3 : ℝ) * Real.log z

noncomputable def ghatYbook (y n : ℝ) : ℝ :=
  1.398 * max (gxbook y n) (hfunbook y) + 17 * (670 / n) ^ 3 / 3

noncomputable def sigbook (x : ℝ) : ℝ :=
  (0.640208 + 366.91 / √x) * Real.log x - 0.021095

noncomputable def Dxbook (x : ℝ) : ℝ :=
  Real.log (2 * √(x / 784)) + cEbook

noncomputable def cLbook (n : ℕ) : ℝ :=
  Real.log (2 * ((n : ℝ) + 1)) + 2

noncomputable def Mexprbook (x : ℝ) (r₂ : ℕ) : ℝ :=
  ghatYbook (x / 49) 150000 * (cLbook 150000 * sigbook x / Dxbook x - 8.6294) +
    ∑ n ∈ Finset.Ioo 150000 r₂,
      ghatYbook (x / 49) n * (Real.log (((n : ℝ) + 1) / n) * sigbook x / Dxbook x) +
    ghatYbook (x / 49) r₂ * (sigbook x - cLbook (r₂ - 1) * sigbook x / Dxbook x)

end Helfgott
