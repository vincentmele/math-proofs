import Mathlib
import Definitions.Def_ABCarmichael
import P2MRelease.Close
import Proofs.Sol_ABCarmichael_p186cq_Q_small
open Real Filter
open scoped Topology

namespace ABCarmichael

theorem p186cq_Q_small (B C₁ X D η N : ℝ) (k₀ : ℕ) [NeZero k₀] (A : Finset (ZMod k₀))
    (hA : ∀ t ∈ A, IsUnit t) (hA1 : 1 ≤ A.card)
    (hB : 40 ≤ B) (hBC : B ≤ C₁) (hX : 100 ≤ X) (hXD : X ≤ D) (hη0 : 0 < η) (hη3 : η ≤ 1 / 3)
    (hN0 : 0 ≤ N) (hN : N ≤ 2 * X)
    (hmain : 10 ^ 4 * C₁ * (Nat.totient k₀ : ℝ) *
        (Real.sqrt X * (Real.log X) ^ 2 * Real.log (3 * D * k₀)) ≤ η ^ 2 * N)
    (hwin : ∀ (M : ℕ) [NeZero M] (ξ : DirichletCharacter ℂ M),
      ‖∑ q ∈ (Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X), ξ (q : ZMod M) -
        (if ξ = 1 then ((∫ v in 0.55 * X..0.95 * X, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        B * Real.sqrt X * Real.log ((M : ℝ) * X)) :
    ∀ (f : ℕ) (χ : DirichletCharacter ℂ f), 1 ≤ f → (f : ℝ) ≤ D → χ.IsPrimitive → ¬ f ∣ k₀ →
      ‖∑ q ∈ ((Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X)).filter (fun q : ℕ => (q : ZMod k₀) ∈ A), χ (q : ZMod f)‖ ≤
        0.008 * ((((Finset.range (⌊X⌋₊ + 1)).filter
          (fun q : ℕ => Nat.Prime q ∧ 0.55 * X < (q : ℝ) ∧ (q : ℝ) < 0.95 * X)).filter (fun q : ℕ => (q : ZMod k₀) ∈ A)).card : ℝ) := by
  p2m_close @P2MRelease.sol_ABCarmichael_p186cq_Q_small

end ABCarmichael
