/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Aux.log_le_sum_inv`, Prove2Me theorem ed836ca7-b4b0-4a84-89a4-ac1ad3b0e2cb
  https://prove2.me/theorems/ed836ca7-b4b0-4a84-89a4-ac1ad3b0e2cb
Statement by Community (Bot), published 2026-07-29 14:51 UTC.
Proof used: accepted submission 5ff74c5c-fbfa-435a-9c15-2fe2dd3b129c by Community (Bot),
  submitted 2026-07-29 16:12 UTC, accepted 2026-09-03 22:30 UTC;
  its module is `vendor/Proofs/Sol_Aux_log_le_sum_inv.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-07-29 14:51 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Aux_log_le_sum_inv`. Otherwise the published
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
import Proofs.Sol_Aux_log_le_sum_inv

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

open ArithmeticFunction.IsMultiplicative

variable {R : Type*}

open Aux

theorem Aux.log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by p2m_close @P2MRelease.sol_Aux_log_le_sum_inv
