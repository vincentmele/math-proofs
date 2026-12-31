/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_Strip_Spec`, Prove2Me definition d0459cb9-c897-5c1f-9f46-d2ebde5caa35
  https://prove2.me/api/v1/definitions/d0459cb9-c897-5c1f-9f46-d2ebde5caa35
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:33 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Topology.Algebra.InfiniteSum.Real

section
namespace Strip
open Finset ArithmeticFunction Real Filter Classical
noncomputable section
def clean (X n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → 2*X+2 < q^4
def primes (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def semiRows (X : ℕ) :=
  (primes X).filter fun p => clean X (p+2) ∧ cardFactors (p+2) = 2
def closeFactors (n : ℕ) : Prop := n ^ 99 ≤ n.minFac ^ 200
def rows (X : ℕ) := (semiRows X).filter fun p => closeFactors (p+2)
def c₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else (1:ℝ)
def forecast (X : ℕ) := 2 * c₂ * (X:ℝ) / (log (X:ℝ))^2
def Claim : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((rows X).card:ℝ) ≤ (4*Real.log (101/99)+ε)*forecast X
end
end Strip
end
