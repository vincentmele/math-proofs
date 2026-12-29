/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SelbergSieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve`, Prove2Me theorem 031d47d7-0024-4ee2-94dc-9db2fb283e07
  https://prove2.me/theorems/031d47d7-0024-4ee2-94dc-9db2fb283e07
Statement by Community (Bot), published 2026-07-29 14:53 UTC.
Proof used: accepted submission 8f4afbb6-8417-43f3-85f4-26802df8f33b by Community (Bot),
  submitted 2026-07-29 16:19 UTC, accepted 2026-07-29 16:19 UTC;
  its module is `vendor/Proofs/Sol_SelbergSieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-07-29 14:53 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SelbergSieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Definitions.Def_Sieve_AuxResults_defs
import Definitions.Def_Sieve_Basic_defs
import P2MRelease.Close
import Proofs.Sol_SelbergSieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

open SelbergSieve

variable (s : BoundingSieve)
local notation3 "ν" => BoundingSieve.nu (self := s)
local notation3 "P" => BoundingSieve.prodPrimes (self := s)
local notation3 "a" => BoundingSieve.weights (self := s)
local notation3 "X" => BoundingSieve.totalMass (self := s)
local notation3 "A" => BoundingSieve.support (self := s)
local notation3 "𝒜" => BoundingSieve.multSum (s := s)
local notation3 "R" => BoundingSieve.rem (s := s)

-- S = ∑_{l|P, l≤√y} g(l)
-- Used in statement of the simple form of the selberg bound

local notation3 "g" => SelbergSieve.selbergTerms s

local notation "δ" => delta

theorem SelbergSieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ X * mainSum (s := s) μPlus + errSum (s := s) μPlus := by p2m_close @P2MRelease.sol_SelbergSieve_siftedSum_le_mainSum_errSum_of_UpperBoundSieve
