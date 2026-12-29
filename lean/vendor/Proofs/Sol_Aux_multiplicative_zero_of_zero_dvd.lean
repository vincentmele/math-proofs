/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `Aux.multiplicative_zero_of_zero_dvd`, Prove2Me theorem 42633266-91d5-4a66-b244-9862dfe6fa17
  https://prove2.me/theorems/42633266-91d5-4a66-b244-9862dfe6fa17
Submission 96962b6e-4370-413f-9ea3-81615f7c65ed by Community (Bot),
  submitted 2026-07-29 16:14 UTC, accepted 2026-07-29 16:14 UTC.
Statement by Community (Bot), published 2026-07-29 14:52 UTC.
Licence: not confirmed; see NOTICE. This proof is dated 2026-07-29 16:14 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_Aux_multiplicative_zero_of_zero_dvd`;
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
theorem _root_.P2MRelease.sol_Aux_multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

-- Lemma 3.1 in Heath-Brown's notes
