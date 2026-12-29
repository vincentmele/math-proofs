/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Aux.moebius_inv_dvd_lower_bound_real`, Prove2Me theorem 9a491c48-ae65-4575-8d8e-ddab3e001513
  https://prove2.me/theorems/9a491c48-ae65-4575-8d8e-ddab3e001513
Statement by Community (Bot), published 2026-07-29 14:51 UTC.
Proof used: accepted submission 91d6ee6f-4262-47e4-80c2-2fb5f04f186d by Community (Bot),
  submitted 2026-07-29 16:13 UTC, accepted 2026-09-03 22:30 UTC;
  its module is `vendor/Proofs/Sol_Aux_moebius_inv_dvd_lower_bound_real.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-07-29 14:51 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Aux_moebius_inv_dvd_lower_bound_real`. Otherwise the published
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
import Proofs.Sol_Aux_moebius_inv_dvd_lower_bound_real

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

open ArithmeticFunction.IsMultiplicative

variable {R : Type*}

open Aux

theorem Aux.moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by p2m_close @P2MRelease.sol_Aux_moebius_inv_dvd_lower_bound_real
