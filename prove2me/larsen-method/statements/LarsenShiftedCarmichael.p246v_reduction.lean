import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246v_reduction (d : ℕ) (hd : 1 ≤ d) (Q X : ℝ) (hQ : 1 ≤ Q) (hX : 1 ≤ X) :
    ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q => 2 * d ∣ q), apError X q ≤
      6 * (1 + Real.log Q) ^ 2 *
          (∑ q₁ ∈ Finset.Icc 1 ⌊Q⌋₊,
            ((Nat.gcd q₁ (2 * d) : ℝ) / ((Nat.totient q₁ : ℝ) * (Nat.totient (2 * d) : ℝ))) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
                ⨆ X' : Set.Icc (0 : ℝ) X, ‖psiPrime χ X'‖) +
        2 * Q / d * (Real.log Q + Real.sqrt X * Real.log X) := by
  sorry

end LarsenShiftedCarmichael
