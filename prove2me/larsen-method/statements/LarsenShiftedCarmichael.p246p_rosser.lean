import Mathlib
import Definitions.Def_TPB_AnalyticNumberTheory_Sieve_LinearSieve
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums

namespace LarsenShiftedCarmichael

theorem p246p_rosser :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : BoundingSieve) (K : ℝ), 0 ≤ S.totalMass →
      2 ≤ K → MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K →
      ∀ (D : ℕ) (z : ℝ), 2 ≤ D → 1 < z →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) →
      2 ≤ Real.log D / Real.log z → (Real.log D / Real.log z) ^ 13 ≤ Real.log D →
      Real.exp 1 ≤ Real.log D →
      S.totalMass * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965f
              (Real.log D / Real.log z) -
            A * Real.exp (Real.sqrt K) * Real.log D ^ (-(1 / 3 : ℝ))) -
        ∑ d ∈ S.prodPrimes.divisors.filter (fun d => d < D), |S.rem d| ≤ S.siftedSum := by
  sorry

end LarsenShiftedCarmichael
