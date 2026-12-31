/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiClaim145CaseAssembly`, Prove2Me definition 73312ad8-beee-5ede-aa86-33af16f5f86d
  https://prove2.me/api/v1/definitions/73312ad8-beee-5ede-aa86-33af16f5f86d
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
set_option maxHeartbeats 800000
/-- The finite Euler product `V(x)` on the production support, repeated here
because the older base-case temporary module cannot be jointly imported with
the current Lemma-8.7 umbrella without a declaration collision. -/
noncomputable def claim14_5VProduct (S : BoundingSieve) (x : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < x),
    (1 - S.nu p)
/-- The explicit quantity on the right of Claim 14.5 after replacing the
source `≪` by a named multiplicative constant.  At κ=1 this uses the literal
`E_N`, represented by `errorEnvelope`, and the finite Euler product `V(D)`.
The source has `exp (sqrt K)/(σ log D)` and a further `(log D)^(-Δ)`. -/
noncomputable def claim14_5Scale
    (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
    (D d Δ σ K s : ℝ) : ℝ :=
  claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
    errorEnvelope H N D d s * (Real.log D) ^ (-Δ)
/-- Exact non-asymptotic interface for Claim 14.5. `Tdisc N D z` is the
(real-parameter) discrete parity sum from the paper; no such object currently
exists in the production API, whose source-faithful discrete model has natural
cutoffs.  `C145` records precisely the implicit absolute constant in `≪`. -/
def Claim14_5Bound
    (Tdisc : ℕ → ℝ → ℝ → ℝ) (S : BoundingSieve) (H : Section13HatLayers)
    (N : ℕ) (D z d Δ σ K s C145 : ℝ) : Prop :=
  Tdisc N D z ≤ C145 * claim14_5Scale S H N D d Δ σ K s
/-- The exact range in which Suzuki invokes Claim 14.5. -/
def Claim14_5Regime (β D σ C1 K ΘK s : ℝ) : Prop :=
  β ≤ s ∧ (Real.log D ≤ C1 * K ^ ΘK ∨ σ ≤ s)
/-- Global continuous clamp of `q_D`; it agrees with `q_D` on `[τ,∞)` and
allows direct use of the global-continuity interface of Lemma 8.7. -/
noncomputable def qDClamp
    (H : Section13HatLayers) (sign : ErrorSign)
    (D d Δ τ t : ℝ) : ℝ :=
  qD H sign D d Δ (max τ t)
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end
