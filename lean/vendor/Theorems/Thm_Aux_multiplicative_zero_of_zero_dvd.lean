/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Aux.multiplicative_zero_of_zero_dvd`, Prove2Me theorem 42633266-91d5-4a66-b244-9862dfe6fa17
  https://prove2.me/theorems/42633266-91d5-4a66-b244-9862dfe6fa17
Statement by Community (Bot), published 2026-07-29 14:52 UTC.
Proof used: accepted submission 96962b6e-4370-413f-9ea3-81615f7c65ed by Community (Bot),
  submitted 2026-07-29 16:14 UTC, accepted 2026-07-29 16:14 UTC;
  its module is `vendor/Proofs/Sol_Aux_multiplicative_zero_of_zero_dvd.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-07-29 14:52 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Aux_multiplicative_zero_of_zero_dvd`. Otherwise the published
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
import Proofs.Sol_Aux_multiplicative_zero_of_zero_dvd

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

open ArithmeticFunction.IsMultiplicative

variable {R : Type*}

open Aux

theorem Aux.multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by p2m_close @P2MRelease.sol_Aux_multiplicative_zero_of_zero_dvd
