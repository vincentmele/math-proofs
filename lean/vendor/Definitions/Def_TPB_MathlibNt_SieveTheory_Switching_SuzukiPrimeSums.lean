/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Definition bundle `TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums`, Prove2Me definition 2849e445-3690-5bbc-a52c-d7ba9084c627
  https://prove2.me/api/v1/definitions/2849e445-3690-5bbc-a52c-d7ba9084c627
  (read by GET; a bundle has no web page of its own, and shows on the pages of the theorems importing it)
By bm, published 2026-12-23 06:55 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This bundle is dated 2026-12-23 06:55 UTC.)
Mechanical edits: this comment only. Otherwise the bundle, byte for byte.
-/
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_Suzuki_SuzukiFiniteAbel
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

section
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 6000000
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open Real Finset
open MeasureTheory intervalIntegral
open scoped Classical
open scoped Asymptotics
namespace Internal
end Internal
open Internal
/-- The standard dimension-one local-product condition
`V(z₁)/V(z₂) ≤ (log z₂/log z₁)(1 + K/log z₁)`.  The product is restricted to
the actual finite sieving primes, so omitted Goldbach primes dividing `N` are
handled without changing the abstract hypothesis. -/
def HasDimensionOneLocalProductBound (S : BoundingSieve) (K : ℝ) : Prop :=
  ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
    ∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤
      Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁)
/-- The finite-support version of Suzuki's ratio `V(w) / V(z)`, restricted to
the actual sieving primes. -/
noncomputable def suzukiLocalRatio
    (S : BoundingSieve) (w z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    (1 - S.nu p)⁻¹
/-- Suzuki's dimension-one local-product error `E(w,z)`. -/
noncomputable def suzukiDimensionOneError
    (S : BoundingSieve) (w z : ℝ) : ℝ :=
  suzukiLocalRatio S w z - Real.log z / Real.log w
/-- The exact finite prime sum on the left side of Suzuki Lemma 8.6 in sieve
dimension one. The suffix product is the finite ratio `V(p)/V(z)`. -/
noncomputable def suzukiLemmaEightSixPrimeSum
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    S.nu p *
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
      H (Real.log D / Real.log p)
/-- Supported primes below the natural cutoff `z`. -/
noncomputable def suzukiSupportedBelow (S : BoundingSieve) (z : ℕ) : Finset ℕ :=
  S.prodPrimes.primeFactors.filter (fun q => q < z)
/-- The finite suffix Euler ratio over supported primes `n ≤ q < z`. -/
noncomputable def suzukiSuffixRatio (S : BoundingSieve) (z n : ℕ) : ℝ :=
  ∏ q ∈ (suzukiSupportedBelow S z).filter (fun q => n ≤ q), (1 - S.nu q)⁻¹
/-- Natural-cutoff version of Suzuki's finite prime sum. -/
noncomputable def suzukiPrimeSumNat
    (S : BoundingSieve) (w z : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => w ≤ p),
    S.nu p * suzukiSuffixRatio S z p * F p
/-- The supported primes in `[w,z)`, sorted and cast to real nodes. -/
noncomputable def suzukiSupportedPrimeNodes
    (S : BoundingSieve) (w z : ℝ) : List ℝ :=
  ((S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)).sort (· ≤ ·)).map
    (fun p : ℕ => (p : ℝ))
/-- The complete real node list: the genuine lower endpoint, all supported
prime jumps, and the genuine upper endpoint. -/
noncomputable def suzukiFiniteNodes
    (S : BoundingSieve) (w z : ℝ) : List ℝ :=
  w :: suzukiSupportedPrimeNodes S w z ++ [z]
/-- The local prime/jump atom attached to two consecutive real nodes. -/
noncomputable def suzukiFiniteNodeAtom
    (S : BoundingSieve) (z x y : ℝ) : ℝ :=
  suzukiLocalRatio S x z - suzukiLocalRatio S y z
/-- Suzuki's source prime atom `ω(p) V(p) / V(z)`. -/
noncomputable def suzukiFinitePrimeAtom
    (S : BoundingSieve) (z : ℝ) (p : ℕ) : ℝ :=
  S.nu p * suzukiLocalRatio S p z
/-- The Suzuki node-atom sum over consecutive pairs of a list. -/
noncomputable def suzukiFiniteNodeAtomSum
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: xs =>
      suzukiFiniteNodeAtom S z x y * g x +
        suzukiFiniteNodeAtomSum S z g (y :: xs)
  | _ => 0
/-- The finite error expression in Suzuki Lemma 8.6. -/
noncomputable def suzukiFiniteErrorVariation
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
  let E := fun x => suzukiDimensionOneError S x z
  let g := fun x => H (Real.log D / Real.log x)
  E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z)
end MathlibNt.SieveTheory.SwitchingPrinciple
end
