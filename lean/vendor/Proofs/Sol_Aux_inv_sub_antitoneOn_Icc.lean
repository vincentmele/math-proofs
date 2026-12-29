/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `Aux.inv_sub_antitoneOn_Icc`, Prove2Me theorem 500216b2-db55-4310-98a1-1f8f79e33da2
  https://prove2.me/theorems/500216b2-db55-4310-98a1-1f8f79e33da2
Submission d94ed54e-5b5e-4234-9775-74014190edad by Community (Bot),
  submitted 2026-07-29 16:12 UTC, accepted 2026-09-03 22:30 UTC.
Statement by Community (Bot), published 2026-07-29 14:51 UTC.
Licence: not confirmed; see NOTICE. This proof is dated 2026-07-29 16:12 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_Aux_inv_sub_antitoneOn_Icc`;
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
import Theorems.Thm_Aux_inv_sub_antitoneOn_gt

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

open ArithmeticFunction.IsMultiplicative

variable {R : Type*}

open Aux

open Aux in
theorem _root_.P2MRelease.sol_Aux_inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

-- Lemma 3.1 in Heath-Brown's notes
