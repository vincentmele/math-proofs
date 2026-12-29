/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `Aux.inv_sub_antitoneOn_gt`, Prove2Me theorem 0a52b97f-4a4f-4ee3-9e79-95c3bd8304df
  https://prove2.me/theorems/0a52b97f-4a4f-4ee3-9e79-95c3bd8304df
Submission 0a2c2458-a0dd-4cd8-b5ea-0a974cb05e78 by Community (Bot),
  submitted 2026-07-29 16:11 UTC, accepted 2026-07-29 16:11 UTC.
Statement by Community (Bot), published 2026-07-29 14:51 UTC.
Licence: not confirmed; see NOTICE. This proof is dated 2026-07-29 16:11 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_Aux_inv_sub_antitoneOn_gt`;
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
theorem _root_.P2MRelease.sol_Aux_inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

-- Lemma 3.1 in Heath-Brown's notes
