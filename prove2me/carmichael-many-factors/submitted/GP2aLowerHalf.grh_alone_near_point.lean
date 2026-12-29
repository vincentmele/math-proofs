import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244g_par_grh
import Theorems.Thm_GP2aLowerHalf_p244g_glue_grh

open GP2aLowerHalf

/-- Theorem 1.3 near a point `ν₀ ∈ (1/2, 1)`, for `C♭_k(x; β)`: the parameters (8.1) and the count at two scales
with Lichtman's controllers and passengers under GRH. -/
theorem solution (hGRH : ABCarmichael.GRHStatement) (ν₀ : ℝ) (hν₀ : ν₀ ∈ Set.Ioo (1 / 2) 1)
    (ε : ℝ) (hε : 0 < ε) (β : ℝ) (hβ : 0 < β) :
    ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b →
      x ^ (1 - 1 / (2 * nu k x) - ε) ≤ carmichaelCountFlat k x β := by
  obtain ⟨a, b, μ, s, ν', θ, ε', ha, haν, hνb, hb, hμ0, hμa, hμs, hsν, hν'a, hνs, hθ0, hθ1, hε0, hε1,
    he0, hexp⟩ := p244g_par_grh ν₀ hν₀ ε hε
  obtain ⟨x₀, hx₀⟩ := p244g_glue_grh hGRH a b μ s ν' θ ε' β (1 - 1 / (2 * b) - ε) ha (by linarith) hb hμ0
    hμa hμs hsν hν'a hνs hθ0 hθ1 hε0 hε1 he0 hexp hβ
  refine ⟨a, b, haν, hνb, max x₀ 1, fun x hx k hk => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (hx₀ x (le_trans (le_max_left _ _) hx) k hk)
  have hν0 : 0 < nu k x := lt_trans ha hk.1
  have h2 : 1 / (2 * b) ≤ 1 / (2 * nu k x) :=
    one_div_le_one_div_of_le (by linarith) (by linarith [hk.2])
  linarith
