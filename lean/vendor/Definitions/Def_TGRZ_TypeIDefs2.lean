/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TGRZ_TypeIDefs2`, Prove2Me definition 39a485b6-e479-598f-a234-9f647c807a84
  https://prove2.me/api/v1/definitions/39a485b6-e479-598f-a234-9f647c807a84
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Barry_Wu, published 2026-12-11 10:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-11 10:14 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib
import Definitions.Def_Helfgott_ArcCounting
import Definitions.Def_Helfgott_MinorTotalNumerics
import Definitions.Def_Helfgott_Smoothings
open MeasureTheory Real Finset
open ArithmeticFunction (vonMangoldt moebius)
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace Helfgott

noncomputable def ebook (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

noncomputable def typeILog (α x D : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊D⌋₊, if Odd m then (μ m : ℂ) *
    ∑ n ∈ Icc 1 ⌊x⌋₊,
      (if Odd n then (Real.log n : ℂ) * ebook (α * m * n) * (etaTwo (m * n / x) : ℂ) else 0) else 0

noncomputable def typeI2book (α x U V : ℝ) : ℂ :=
  ∑ v ∈ Icc 1 ⌊V⌋₊, if Odd v then (Λ v : ℂ) *
    ∑ u ∈ Icc 1 ⌊U⌋₊, (if Odd u then (μ u : ℂ) *
      ∑ n ∈ Icc 1 ⌊x⌋₊,
        (if Odd n then ebook (α * v * u * n) * (etaTwo (v * u * n / x) : ℂ) else 0) else 0) else 0

noncomputable def typeIIbook (α x : ℝ) (U V : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, if Odd m then (∑ d ∈ m.divisors.filter (U < ·), (μ d : ℂ)) *
    ∑ n ∈ Icc 1 ⌊x⌋₊, (if Odd n ∧ V < n then (Λ n : ℂ) * ebook (α * m * n) *
      (etaTwo (m * n / x) : ℂ) else 0) else 0

end Helfgott
