import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_mean_of_product
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212e_pool_phase_cont : Continuous phase := by
  unfold phase
  fun_prop

private lemma p212e_pool_cont (P : Finset ℕ) (ρ : ℝ) (x : Σ f : ℕ, DirichletCharacter ℂ f) :
    Continuous (poolWeight P ρ x) := by
  unfold poolWeight
  have := p212e_pool_phase_cont
  fun_prop

private theorem p212e_pool_main (P : Finset ℕ) (hP : P.Nonempty) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (x : Σ f : ℕ, DirichletCharacter ℂ f) :
    ContinuousOn (poolWeight P ρ x) (Set.Icc 0 1) ∧ (∀ θ : ℝ, 0 ≤ poolWeight P ρ x θ) ∧
      (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ) ≤
        Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) := by
  refine ⟨(p212e_pool_cont P ρ x).continuousOn, fun θ => ?_, ?_⟩
  · unfold poolWeight
    exact Finset.prod_nonneg fun p _ => norm_nonneg _
  · have hN : 1 ≤ P.card := Finset.card_pos.mpr hP
    have key := (mean_of_product P.card hN ρ hρ0 hρ1
      (fun i => x.2 ((P.equivFin.symm i : ℕ) : ZMod x.1))
      (fun i => DirichletCharacter.norm_le_one _ _)).1
    have h2 := (mean_of_product P.card hN ρ hρ0 hρ1
      (fun i => x.2 ((P.equivFin.symm i : ℕ) : ZMod x.1))
      (fun i => DirichletCharacter.norm_le_one _ _)).2
    have heq : ∀ θ : ℝ, poolWeight P ρ x θ =
        ∏ i : Fin P.card, ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * x.2 ((P.equivFin.symm i : ℕ) : ZMod x.1)
          * phase θ‖ := by
      intro θ
      unfold poolWeight
      rw [← Finset.prod_coe_sort P]
      exact (Equiv.prod_comp P.equivFin.symm
        (fun p : P => ‖(1 - (ρ : ℂ)) + (ρ : ℂ) * x.2 ((p : ℕ) : ZMod x.1) * phase θ‖)).symm
    simp only [heq]
    exact key.trans h2

end ABCarmichaelOmega

open ABCarmichaelOmega in
theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212e_pool (P : Finset ℕ) (hP : P.Nonempty) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (x : Σ f : ℕ, DirichletCharacter ℂ f) :
    ContinuousOn (poolWeight P ρ x) (Set.Icc 0 1) ∧ (∀ θ : ℝ, 0 ≤ poolWeight P ρ x θ) ∧
      (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ) ≤
        Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) :=
  p212e_pool_main P hP ρ hρ0 hρ1 x
