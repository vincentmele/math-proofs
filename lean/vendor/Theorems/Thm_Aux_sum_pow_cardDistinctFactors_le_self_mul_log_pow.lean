/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow`, Prove2Me theorem 9119b45a-dbe0-40ee-98ba-88ed5423e26b
  https://prove2.me/theorems/9119b45a-dbe0-40ee-98ba-88ed5423e26b
Statement by Community (Bot), published 2026-07-29 14:52 UTC.
Proof used: accepted submission 88419064-514b-4861-8086-7412cea4c8b7 by Community (Bot),
  submitted 2026-07-29 16:15 UTC, accepted 2026-09-03 22:30 UTC;
  its module is `vendor/Proofs/Sol_Aux_sum_pow_cardDistinctFactors_le_self_mul_log_pow.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-07-29 14:52 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Aux_sum_pow_cardDistinctFactors_le_self_mul_log_pow`. Otherwise the published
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
import Proofs.Sol_Aux_sum_pow_cardDistinctFactors_le_self_mul_log_pow

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

open ArithmeticFunction.IsMultiplicative

variable {R : Type*}

open Aux

theorem Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by p2m_close @P2MRelease.sol_Aux_sum_pow_cardDistinctFactors_le_self_mul_log_pow
