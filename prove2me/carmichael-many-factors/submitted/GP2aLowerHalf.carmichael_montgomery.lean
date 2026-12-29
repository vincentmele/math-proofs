import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_montgomery_APstar
import Theorems.Thm_GP2aLowerHalf_carmichael_hierarchy

open GP2aLowerHalf

/-- Corollary 1.7: Hypothesis M gives `AP*(θ; B)` for every `B > max(1, 2θ)` (Lemma 5.6), and Theorem 1.6(ii) at a `θ`
close enough to `1` gives the exponent `ν − ε`. -/
theorem solution (hGRH : ABCarmichael.GRHStatement) (hM : HypothesisM)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (nu k x - ε) ≤ carmichaelCount k x := by
  rcases I.eq_empty_or_nonempty with hIe | hIne
  · exact ⟨0, fun x _ k hk => by rw [hIe] at hk; exact absurd hk (Set.notMem_empty _)⟩
  obtain ⟨νm, hνmI, hνm⟩ := hI.exists_isLeast hIne
  have hνm2 : 1 / 2 < νm := (hIsub hνmI).1
  -- θ < 1 with θ ≥ 1 − ε/2 and 1/(2θ) < min I
  set θ := max (1 - ε / 2) ((1 + 1 / (2 * νm)) / 2) with hθdef
  have hq : 1 / (2 * νm) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ1 : θ < 1 := max_lt (by linarith) (by linarith)
  have hθge : 1 - ε / 2 ≤ θ := le_max_left _ _
  have hθgt : 1 / (2 * νm) < θ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hq0 : 0 < 1 / (2 * νm) := div_pos one_pos (by linarith)
  have hνmne : νm ≠ 0 := ne_of_gt (by linarith)
  have hθ0 : 1 / 2 < θ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hθpos : 0 < θ := by linarith
  have hAP : ∀ B : ℝ, 2 * θ < B → APStarB θ B := fun B hB =>
    montgomery_APstar hM θ B hθpos hθ1 (max_lt (by linarith) hB)
  have hsub : I ⊆ Set.Ioo (1 / (2 * θ)) 1 := by
    intro ν hν
    refine ⟨lt_of_lt_of_le ?_ (hνm hν), (hIsub hν).2⟩
    calc 1 / (2 * θ) < 1 / (2 * (1 / (2 * νm))) := by
          apply one_div_lt_one_div_of_lt (by linarith); linarith
      _ = νm := by field_simp
  obtain ⟨x₁, hx₁⟩ := (carmichael_hierarchy hGRH θ hθ0 hθ1).2 hAP I hI hsub (ε / 2) (by linarith)
  refine ⟨max x₁ 1, fun x hx k hk => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hc : cTheta θ (nu k x) = θ * nu k x := by
    unfold cTheta; rw [if_pos (le_of_lt (hsub hk).1)]
  have hν1 : nu k x < 1 := (hIsub hk).2
  have hν0 : 0 < nu k x := by linarith [(hIsub hk).1]
  calc x ^ (nu k x - ε) ≤ x ^ (cTheta θ (nu k x) - ε / 2) := by
        apply Real.rpow_le_rpow_of_exponent_le hx1
        rw [hc]; nlinarith [mul_nonneg (sub_nonneg.2 hθ1.le) (sub_nonneg.2 hν1.le)]
    _ ≤ carmichaelCount k x := hx₁ x (le_trans (le_max_left _ _) hx) k hk
