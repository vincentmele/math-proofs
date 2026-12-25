import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import Definitions.Def_CarmichaelShortT11

namespace CarmichaelShort

theorem t11_regions (L' : ℕ) [NeZero L'] (P P' : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (X ℓ h ρ T D η J C4 Kc V M : ℝ) (Φ : ℝ → ℝ)
    (Fm : DirichletCharacter ℂ L' → (Σ f : ℕ, DirichletCharacter ℂ f))
    (hX : 16 ≤ X) (hℓ : 1 ≤ ℓ)
    (hP' : ∀ p ∈ P', p.Prime ∧ X / 2 < p ∧ (p : ℝ) ≤ X ∧ Nat.Coprime p L')
    (hP : ∀ p ∈ P, 0 < p)
    (hPP : P' ⊆ P) (hcard : P.card ≤ P'.card + k)
    (hqs : ∀ j, (qs j).Prime ∧ Nat.Coprime (qs j) L')
    (hρ0 : 0 < ρ) (hρ : ρ ≤ η / 4) (hη0 : 0 < η) (hη3 : η ≤ 1 / 3)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hΦi : MeasureTheory.Integrable Φ) (hΦc : Continuous Φ) (hΦb : ∀ ω, |Φ ω| ≤ h / 2)
    (hD1 : 1 ≤ D) (hH : (Fintype.card (DirichletCharacter ℂ L') : ℝ) ≤ D)
    (hT0 : 0 < T) (hJ : 4 ≤ J) (heJ : Real.exp J = 10 ^ 6 * D * ℓ / h)
    (hTail : ∫ ω in {ω : ℝ | T < |ω|}, |Φ ω| ≤ 10 ^ 3 * (J + 1) ^ 2 * Real.exp (-(2 * J)))
    (hFm : ∀ ϑ, IsPrimCond D (Fm ϑ) ∧ (ϑ ≠ 1 → (Fm ϑ).1 ≠ 1) ∧
        ∀ n : ℕ, n.Coprime L' → ϑ (n : ZMod L') = (Fm ϑ).2 (n : ZMod (Fm ϑ).1))
    (hM : M = ρ * P'.card) (hM0 : 0 < M)
    (hV : 1 / 4 * M * Real.log X ^ 2 ≤ V ∧ V ≤ 2 * M * Real.log X ^ 2)
    (hVℓ : 4 * Real.pi * M * Real.log X ^ 2 ≤ ℓ ^ 2)
    (hLL : h / 2 * (2 * Real.pi * V) ^ (-(1 / 2 : ℝ)) * (1 - C4 * M ^ (-(1 / 8 : ℝ))) ≤
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ ω in Set.Icc (-(1 / (10 * Real.log X))) (1 / (10 * Real.log X)),
            T11.Gint P' qs ρ ℓ h Φ (1 : DirichletCharacter ℂ L') ω).re)
    (hC4 : C4 * M ^ (-(1 / 8 : ℝ)) ≤ 1 / 10)
    (hSp : ∀ ω : ℝ, ω ≠ 0 → |ω| ≤ 40 →
        1 / (2 * (384 * Real.pi) ^ 2) * P'.card * ω ^ 2 / (X / (P'.card * Real.log X)) ^ 2 ≤
          ∑ p ∈ P', distNearestInt (ω * Real.log p / (2 * Real.pi)) ^ 2)
    (hH2 : Real.log (200 * ℓ) ≤
        1 / (2 * (384 * Real.pi) ^ 2) * M / (25 * ((X / (P'.card * Real.log X)) * Real.log X) ^ 2))
    (hCorr : ∑ ϑ : DirichletCharacter ℂ L', ∫ ω in exceptionalSet' P T η (Fm ϑ),
        ∏ j, ‖(1 + (Fm ϑ).2 (qs j : ZMod (Fm ϑ).1) * (((qs j : ℕ) : ℂ) ^ ((ω : ℂ) * Complex.I))) / 2‖
          ≤ 9 / 2 * Kc * (0.77 : ℝ) ^ k)
    (hK3 : 9 / 2 * Kc * (0.77 : ℝ) ^ k * ℓ ≤ 1 / 2)
    (h4 : 4 * T * D * ℓ ≤ Real.exp ((1 - 2 * η) * M))
    (hk : 5 * (k : ℝ) ≤ η * P'.card) :
    h / (4 * (Fintype.card (DirichletCharacter ℂ L') : ℝ) * ℓ) ≤
      ((1 / (Fintype.card (DirichletCharacter ℂ L') : ℂ)) *
        ∑ ϑ : DirichletCharacter ℂ L',
          (((1 / (2 * Real.pi) : ℝ)) : ℂ) * ∫ ω : ℝ, T11.Gint P' qs ρ ℓ h Φ ϑ ω).re := by sorry

end CarmichaelShort
