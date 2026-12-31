/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiLemma144ErrorObjects`, Prove2Me definition 627f2938-13a4-52f3-bc6c-4b989ab9484d
  https://prove2.me/api/v1/definitions/627f2938-13a4-52f3-bc6c-4b989ab9484d
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 07:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 07:35 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

section
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
/-- The two signs occurring in the Section 13 majorants. -/
inductive ErrorSign
  | plus
  | minus
  deriving DecidableEq, Repr
namespace ErrorSign
/-- Reversal of sign, used because the induction step changes parity. -/
def opposite : ErrorSign → ErrorSign
  | .plus => .minus
  | .minus => .plus
/-- Suzuki's convention: odd depth uses `+`, even depth uses `-`. -/
def ofDepth (N : ℕ) : ErrorSign := if Odd N then .plus else .minus
/-- Suzuki's `ε₊=1`, `ε₋=0`. -/
def epsilon : ErrorSign → ℝ
  | .plus => 1
  | .minus => 0
end ErrorSign
/-- The two positive Section 13 majorants `T̂⁺` and `T̂⁻`.
At κ = 1 Suzuki is in the `κ > 1/2` branch of (13.1), hence `κ̂ = κ = 1`:
`δ` does not occur in this branch.  The functions remain analytic input here. -/
structure Section13HatLayers where
  betaHat : ℝ
  Tplus : ℝ → ℝ
  Tminus : ℝ → ℝ
/-- Signed lookup for `T̂⁺` and `T̂⁻`. -/
def Section13HatLayers.T (H : Section13HatLayers) : ErrorSign → ℝ → ℝ
  | .plus => H.Tplus
  | .minus => H.Tminus
/-- At κ=1, equation (13.1) gives `κ̂ = κ = 1`. -/
def Section13HatLayers.kappaHat (_H : Section13HatLayers) : ℝ := 1
/-- Exact κ=1 specialization of Suzuki's
`E_N(D,s) = (1+s^d/log D)^s s^(κ̂-κ+1) T̂^±(s)`.
The sign is `+` for odd `N` and `-` for even `N`. -/
noncomputable def errorEnvelope
    (H : Section13HatLayers) (N : ℕ) (D d s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ s *
    s ^ (H.kappaHat - 1 + 1) * H.T (ErrorSign.ofDepth N) s
/-- Exact κ=1 specialization of Suzuki's `q_D^±`. -/
noncomputable def qD
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ (s - 1) *
    (s - 1) ^ (H.kappaHat - 1 + 1) * H.T sign (s - 1) *
      (s / (s - 1)) ^ Δ
/-- Exact κ=1 specialization of Suzuki's auxiliary
`Λ_ε^±(t) = (1+(t+ε)^d/log D)^t t^(κ̂+1) T̂^±(t)`, `ε=0,1`. -/
noncomputable def lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t *
    t ^ (H.kappaHat + 1) * H.T sign t
/-- The pointwise majorization used to pass from inherited `E_{N-1}` to
`(log D)^(-Δ) q_D^∓`.  Its proof is the genuinely analytic/base-comparison
part immediately before (14.13), so it is represented as a premise. -/
def Claim14_13PointwisePremise
    (H : Section13HatLayers) (N : ℕ) (D d Δ s x : ℝ) : Prop :=
  errorEnvelope H (N - 1) x d (s - 1) * (Real.log x) ^ (-Δ) ≤
    (Real.log D) ^ (-Δ) * qD H (ErrorSign.ofDepth N).opposite D d Δ s
/-- Analytic Claim 14.6(i), deliberately left as a named premise. -/
def Claim14_6_MonotoneLambdaPremise
    (H : Section13HatLayers) (D d σ : ℝ) : Prop :=
  ∀ sign ε, ε = 0 ∨ ε = 1 →
    AntitoneOn (lambda H sign D d ε) (Icc (H.betaHat + sign.epsilon) σ)
/-- Analytic Claim 14.6(ii), deliberately left as a named premise. -/
def Claim14_6_MonotoneQPremise
    (H : Section13HatLayers) (D d Δ σ : ℝ) : Prop :=
  ∀ sign : ErrorSign,
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t)
      (Ioc (H.betaHat + sign.epsilon) σ)
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end
