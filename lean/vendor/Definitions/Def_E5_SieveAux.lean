/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `E5_SieveAux`, Prove2Me definition 78c8d4ff-25c5-5ff1-9d44-ee0755bb9dcb
  https://prove2.me/api/v1/definitions/78c8d4ff-25c5-5ff1-9d44-ee0755bb9dcb
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By Rasmus Østergaard, published 2026-12-21 12:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-21 12:36 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_Sieve_SelbergBounds_defs

set_option lang.lemmaCmd true

open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve Sieve

noncomputable section
namespace Erdos5.SieveAux

theorem CompletelyMultiplicative.isMultiplicative {f : ArithmeticFunction ℝ} (hf : Sieve.CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩

/-
Proposed generalisation :

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve)
    (hnu : CompletelyMultiplicative s.nuDivSelf) (hnu_nonneg : ∀ n, 0 ≤ s.nuDivSelf n)
    (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nuDivSelf p < 1):
    s.selbergBoundingSum ≥ ∑ m in
      (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes),
      s.nu m
-/

section HarmonicLog
open Nat Finset

end HarmonicLog

end Erdos5.SieveAux
