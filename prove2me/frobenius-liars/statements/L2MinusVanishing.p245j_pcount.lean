import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_lemma_4_5_siegel_walfisz_pi

namespace L2MinusVanishing

theorem p245j_pcount :
    ∃ x₁ : ℝ, ∀ (x Y : ℝ) (M c : ℕ), x₁ ≤ x → 1 ≤ M → (M : ℝ) ≤ Real.log x → Nat.Coprime c M →
      x ^ (3 / 5 : ℝ) ≤ Y → Y ≤ x →
        Y / (4 * (Nat.totient M : ℝ) * Real.log x) ≤
          (((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun P : ℕ => P.Prime ∧ Real.sqrt x < P ∧ P ≡ c [MOD M])).card : ℝ) := by
  sorry

end L2MinusVanishing
