/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Submission_BombieriVinogradov_Definitions_VaughanIdentity`, Prove2Me definition 41c64940-6e84-518b-8de5-516e6e4920f5
  https://prove2.me/api/v1/definitions/41c64940-6e84-518b-8de5-516e6e4920f5
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 08:17 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 08:17 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
/-- Truncate an arithmetic function to positive arguments at most `cutoff`. -/
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
/-- The von Mangoldt head `F = Lambda_{<=u}`. -/
def lambdaHead (u : Nat) : ArithmeticFunction Real :=
  truncateLE ArithmeticFunction.vonMangoldt u
/-- The real-valued Moebius head `G = mu_{<=v}`. -/
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
/-- First Type I kernel, corresponding to `G * log`. -/
def typeI1Kernel (v : Nat) : ArithmeticFunction Real :=
  moebiusHead v * ArithmeticFunction.log
/-- Second Type I kernel, corresponding to `F * G * zeta`. -/
def typeI2Kernel (u v : Nat) : ArithmeticFunction Real :=
  lambdaHead u * moebiusHead v * ArithmeticFunction.zeta
/-- Type II kernel formed from the complementary von Mangoldt and Moebius tails. -/
def typeIIKernel (u v : Nat) : ArithmeticFunction Real :=
  (ArithmeticFunction.log - lambdaHead u * ArithmeticFunction.zeta) *
    ((ArithmeticFunction.moebius : ArithmeticFunction Real) - moebiusHead v)
/-- Weight one real arithmetic kernel by a complex test function through `y`. -/
def weightedKernelSum (kernel : ArithmeticFunction Real)
    (y : Nat) (f : Nat -> Complex) : Complex :=
  ∑ n ∈ Icc 1 y, (kernel n : Complex) * f n
/-- The finite von Mangoldt sum on the left side of Vaughan's identity. -/
def mangoldtSum (y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum ArithmeticFunction.vonMangoldt y f
/-- The first Type I piece. Its Moebius cutoff is `v`, as required by `G`. -/
def vaughanS1 (v y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum (typeI1Kernel v) y f
/-- The second Type I piece. -/
def vaughanS2 (u v y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum (typeI2Kernel u v) y f
/-- The Type II piece, with a positive sign in the corrected identity. -/
def vaughanS3 (u v y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum (typeIIKernel u v) y f
/-- The truncated von Mangoldt remainder `F`, hence cut off at `u`. -/
def vaughanS4 (u y : Nat) (f : Nat -> Complex) : Complex :=
  weightedKernelSum (lambdaHead u) y f
end BombieriVinogradov.VaughanIdentity
end
end
