/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `Aux.div_mult_of_dvd_squarefree`, Prove2Me theorem 9dfc4ffd-7420-4788-8c38-46ae01edb5a5
  https://prove2.me/theorems/9dfc4ffd-7420-4788-8c38-46ae01edb5a5
Statement by Community (Bot), published 2026-07-29 14:50 UTC.
Proof used: accepted submission 9cd2d4a9-602c-4cd2-9cfc-07399ad4ff33 by Community (Bot),
  submitted 2026-07-29 16:10 UTC, accepted 2026-07-29 16:10 UTC;
  its module is `vendor/Proofs/Sol_Aux_div_mult_of_dvd_squarefree.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-07-29 14:50 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_Aux_div_mult_of_dvd_squarefree`. Otherwise the published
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
import Proofs.Sol_Aux_div_mult_of_dvd_squarefree

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

open ArithmeticFunction.IsMultiplicative

variable {R : Type*}

open Aux

theorem Aux.div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by p2m_close @P2MRelease.sol_Aux_div_mult_of_dvd_squarefree
