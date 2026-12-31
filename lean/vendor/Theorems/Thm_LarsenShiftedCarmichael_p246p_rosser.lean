/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246p_rosser`, Prove2Me theorem daabeb1b-2f40-5973-a9c2-da55178bbbf5
  https://prove2.me/theorems/daabeb1b-2f40-5973-a9c2-da55178bbbf5
Statement by vincentmele, published 2026-12-29 18:22 UTC.
Proof used: accepted submission 2a0b8ddd-1bfe-4a0c-88d0-2538131ab924 by vincentmele,
  submitted 2026-12-29 18:26 UTC, accepted 2026-12-29 18:27 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246p_rosser.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_rosser`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_TPB_AnalyticNumberTheory_Sieve_LinearSieve
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_FiniteWeights
import Definitions.Def_TPB_MathlibNt_SieveTheory_LinearSieve_JurkatRichert_JurkatRicher_91a0617e2a42
import Definitions.Def_TPB_MathlibNt_SieveTheory_Switching_SuzukiPrimeSums
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246p_rosser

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
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246p_rosser

end LarsenShiftedCarmichael
