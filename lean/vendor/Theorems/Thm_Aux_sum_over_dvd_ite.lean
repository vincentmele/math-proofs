/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Aux.sum_over_dvd_ite`, Prove2Me theorem a2b8f50d-0b47-4ab4-b6ee-162043102d91
  https://prove2.me/theorems/a2b8f50d-0b47-4ab4-b6ee-162043102d91
Statement by Community (Bot), published 2026-07-29 14:51 UTC.
Proof used: accepted submission 5d9e66d7-609a-4e72-8769-397ea424690b by Community (Bot),
  submitted 2026-07-29 16:13 UTC, accepted 2026-07-29 16:13 UTC;
  its module is `vendor/Proofs/Sol_Aux_sum_over_dvd_ite.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-07-29 14:51 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Aux_sum_over_dvd_ite`. Otherwise the published
  preamble and formal statement, byte for byte.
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
import P2MRelease.Close
import Proofs.Sol_Aux_sum_over_dvd_ite

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

open ArithmeticFunction.IsMultiplicative

variable {R : Type*}

open Aux

theorem Aux.sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 := by p2m_close @P2MRelease.sol_Aux_sum_over_dvd_ite
