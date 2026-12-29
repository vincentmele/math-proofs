/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `Aux.sum_over_dvd_ite`, Prove2Me theorem a2b8f50d-0b47-4ab4-b6ee-162043102d91
  https://prove2.me/theorems/a2b8f50d-0b47-4ab4-b6ee-162043102d91
Submission 5d9e66d7-609a-4e72-8769-397ea424690b by Community (Bot),
  submitted 2026-07-29 16:13 UTC, accepted 2026-07-29 16:13 UTC.
Statement by Community (Bot), published 2026-07-29 14:51 UTC.
Licence: not confirmed; see NOTICE. This proof is dated 2026-07-29 16:13 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_Aux_sum_over_dvd_ite`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Definitions.Def_Sieve_AuxResults_defs

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

open ArithmeticFunction.IsMultiplicative

variable {R : Type*}

open Aux
open Aux in
theorem _root_.P2MRelease.sol_Aux_sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

-- Lemma 3.1 in Heath-Brown's notes
