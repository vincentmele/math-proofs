import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

namespace LarsenShiftedCarmichael

open Classical in
theorem p246v_perd (A : ℕ) (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X)))
    (C₄ C₅ x₅ : ℝ) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅)
    (hL4 : ∀ x : ℝ, 2 ≤ x → vaughanSum (x ^ ((1 : ℝ) / 6)) 0 x 0 (fun _ => 1) ≤ C₄ * x * Real.log x ^ 4)
    (hL5 : ∀ x : ℝ, x₅ ≤ x → vaughanSum (Real.log x ^ (2 * (A : ℝ))) 0 x 0 (fun _ => 1) ≤
        C₅ * x / Real.log x ^ (2 * (A : ℝ)))
    (δ x T D₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3) (hx16 : 16 ≤ x) (hx5 : x₅ ≤ x) (hD₀ : 1 ≤ D₀)
    (hT : T ≤ Real.sqrt x) (hQD : x ^ (6 * δ) ≤ D₀ * x)
    (d : ℕ) (hdD : D₀ ≤ (d : ℝ)) (hdT : (d : ℝ) ≤ T) (hdφ : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ))
    (hodd : ¬ 2 ∣ d)
    (hsd : ∀ q₁ : ℕ, 1 ≤ q₁ → s ⌊T * x⌋₊ ∣ q₁ →
      ¬ (2 * (q₁ : ℝ) / Real.log x ^ (2 * A) < (Nat.gcd q₁ (2 * d) : ℝ))) :
    ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q ≤
      x * ((24 * C₅ + 384 * C₄) * (1 + Real.log x) ^ 6 / Real.log x ^ (2 * A) +
          24 * (1 + Real.log x) ^ 2 * Real.exp (-(c * Real.sqrt (Real.log x - 1))) +
          144 * (1 + Real.log x) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * Real.log x)) / x ^ ((1 : ℝ) / 4) +
          6 * (Real.log x * x ^ δ / Real.sqrt x)) +
        24 * (1 + Real.log x) ^ 2 * x *
          ∑ q₁ ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q₁ : ℕ =>
              Real.exp (c * Real.sqrt (Real.log ⌊T * x⌋₊)) < (q₁ : ℝ) ∧
                2 * (q₁ : ℝ) / Real.log x ^ (2 * A) < (Nat.gcd q₁ (2 * d) : ℝ)),
            ((q₁ : ℝ) / (Nat.totient q₁ : ℝ)) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q₁)).filter (fun χ => χ.IsPrimitive),
                ⨆ Y : Set.Icc (0 : ℝ) (T * x), (fun X' => 1 / max X' (D₀ * x)) Y * ‖psiPrime χ Y‖ := by
  sorry

end LarsenShiftedCarmichael
