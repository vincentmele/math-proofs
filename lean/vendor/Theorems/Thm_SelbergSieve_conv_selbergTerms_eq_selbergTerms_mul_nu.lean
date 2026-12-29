/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `SelbergSieve.conv_selbergTerms_eq_selbergTerms_mul_nu`, Prove2Me theorem 335a8456-a588-4900-931d-a2aba42778a2
  https://prove2.me/theorems/335a8456-a588-4900-931d-a2aba42778a2
Statement by Community (Bot), published 2026-07-29 14:53 UTC.
Proof used: accepted submission 6560bc6e-306d-4bcb-84a0-ec7b8c66e2ce by Community (Bot),
  submitted 2026-07-29 16:17 UTC, accepted 2026-09-03 22:35 UTC;
  its module is `vendor/Proofs/Sol_SelbergSieve_conv_selbergTerms_eq_selbergTerms_mul_nu.lean`.
Licence: not confirmed; see NOTICE. This statement is dated 2026-07-29 14:53 UTC, before 2026-09-24 15:55 UTC,
  from when Prove2Me's terms put public contributions under the Apache License 2.0.
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_SelbergSieve_conv_selbergTerms_eq_selbergTerms_mul_nu`. Otherwise the published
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
import Proofs.Sol_SelbergSieve_conv_selbergTerms_eq_selbergTerms_mul_nu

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

theorem SelbergSieve.conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ P) :
    (∑ l ∈ divisors P, if l ∣ d then g l else 0) = g d * (ν d)⁻¹ := by p2m_close @P2MRelease.sol_SelbergSieve_conv_selbergTerms_eq_selbergTerms_mul_nu
