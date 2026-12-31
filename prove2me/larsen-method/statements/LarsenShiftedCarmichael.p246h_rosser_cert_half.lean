import Mathlib

namespace LarsenShiftedCarmichael

theorem p246h_rosser_cert_half (P D : ℕ) (hP : Squarefree P) (hD : ∀ p ∈ P.primeFactors, p < D)
    (n : ℕ) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, (if d ∈ P.divisors ∧ d < D ∧
          ∀ p ∈ d.primeFactors, Even (d.primeFactors.filter (fun q => p ≤ q)).card →
            (d.primeFactors.filter (fun q => p ≤ q)).prod id * p < D
        then (-1 : ℝ) ^ d.primeFactors.card else 0) ≤
      if n = 1 then 1 else 0 := by
  sorry

end LarsenShiftedCarmichael
