/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p212e_sums`, Prove2Me theorem 54750d55-037d-5d1e-a075-d35360855d06
  https://prove2.me/theorems/54750d55-037d-5d1e-a075-d35360855d06
Submission 54f2f762-81ae-4266-8b24-e5f8b661feb2 by vincentmele,
  submitted 2026-12-25 00:53 UTC, accepted 2026-12-25 00:54 UTC.
Statement by vincentmele, published 2026-12-25 00:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 00:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p212e_sums`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_p212e_pool
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212e_sums_finite (P : Finset ℕ) (D η : ℝ) : (exceptionalChars P D η).Finite := by
  refine ((Set.finite_Icc 1 ⌊D⌋₊).biUnion fun f _ =>
    Set.finite_range (fun χ : DirichletCharacter ℂ f => (⟨f, χ⟩ : Σ f : ℕ, DirichletCharacter ℂ f))).subset ?_
  intro x hx
  obtain ⟨h1, h2, -, -⟩ := hx
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_Icc]
  exact ⟨x.1, ⟨h1, Nat.le_floor h2⟩, x.2, rfl⟩

private lemma p212e_sums_integrand_nonneg {k : ℕ} (P : Finset ℕ) (hP : P.Nonempty) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 2) (qs : Fin k → ℕ) (x : Σ f : ℕ, DirichletCharacter ℂ f) :
    0 ≤ ∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖ := by
  refine intervalIntegral.integral_nonneg zero_le_one fun θ _ => ?_
  exact mul_nonneg ((p212e_pool P hP ρ hρ0 hρ1 x).2.1 θ)
    (Finset.prod_nonneg fun j _ => norm_nonneg _)

private theorem p212e_sums_main {k : ℕ} (P : Finset ℕ) (hP : P.Nonempty) (D : ℝ) (k₀ L' : ℕ)
    (hcop : Nat.gcd L' k₀ = 1) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (qs : Fin k → ℕ) (K B : ℝ)
    (hK : ((exceptionalChars P D (1 / 3 : ℝ)).ncard : ℝ) ≤ K)
    (hB : Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) ≤ B) :
    (∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
        (∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖) ≤
      ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀},
        (∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖)) ∧
    (∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀},
        (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ)) ≤ K * B := by
  have hfin := p212e_sums_finite P D (1 / 3 : ℝ)
  have hS1 : {x : Σ f : ℕ, DirichletCharacter ℂ f | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧
      x.2 ≠ 1 ∧ x.1 ∣ L'}.Finite := hfin.subset fun x hx => hx.1
  have hS2 : {x : Σ f : ℕ, DirichletCharacter ℂ f | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧
      ¬ x.1 ∣ k₀}.Finite := hfin.subset fun x hx => hx.1
  constructor
  · rw [finsum_mem_eq_finite_toFinset_sum _ hS1, finsum_mem_eq_finite_toFinset_sum _ hS2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
      p212e_sums_integrand_nonneg P hP ρ hρ0 hρ1 qs x
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    obtain ⟨hxE, hne, hdiv⟩ := hx
    refine ⟨hxE, fun hd => ?_⟩
    have h1 : x.1 ∣ Nat.gcd L' k₀ := Nat.dvd_gcd hdiv hd
    rw [hcop] at h1
    have h1' : x.1 = 1 := Nat.dvd_one.mp h1
    obtain ⟨f, χ⟩ := x
    have h1'' : f = 1 := h1'
    subst h1''
    exact hne (Subsingleton.elim (α := DirichletCharacter ℂ 1) _ _)
  · rw [finsum_mem_eq_finite_toFinset_sum _ hS2]
    have hB0 : 0 ≤ B := le_trans (Real.sqrt_nonneg _) hB
    have hterm : ∀ x ∈ hS2.toFinset, (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ) ≤ B := fun x _ =>
      ((p212e_pool P hP ρ hρ0 hρ1 x).2.2).trans hB
    have hcard : (hS2.toFinset.card : ℝ) ≤ K := by
      refine le_trans ?_ hK
      rw [← Set.ncard_eq_toFinset_card _ hS2]
      have hsub : {x : (Σ f : ℕ, DirichletCharacter ℂ f) | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀}
          ⊆ exceptionalChars P D (1 / 3 : ℝ) := fun x hx => hx.1
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    calc _ ≤ ∑ x ∈ hS2.toFinset, B := Finset.sum_le_sum hterm
      _ = hS2.toFinset.card * B := by simp
      _ ≤ K * B := mul_le_mul_of_nonneg_right hcard hB0

end ABCarmichaelOmega

open ABCarmichaelOmega in
theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p212e_sums {k : ℕ} (P : Finset ℕ) (hP : P.Nonempty) (D : ℝ) (k₀ L' : ℕ)
    (hcop : Nat.gcd L' k₀ = 1) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (qs : Fin k → ℕ) (K B : ℝ)
    (hK : ((exceptionalChars P D (1 / 3 : ℝ)).ncard : ℝ) ≤ K)
    (hB : Real.sqrt (Real.pi / (8 * ρ * (1 - ρ) * P.card)) ≤ B) :
    (∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ x.2 ≠ 1 ∧ x.1 ∣ L'},
        (∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖) ≤
      ∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀},
        (∫ θ in (0 : ℝ)..1,
          poolWeight P ρ x θ * ∏ j, ‖(1 + x.2 ((qs j : ℕ) : ZMod x.1) * phase θ) / 2‖)) ∧
    (∑ᶠ x ∈ {x | x ∈ exceptionalChars P D (1 / 3 : ℝ) ∧ ¬ x.1 ∣ k₀},
        (∫ θ in (0 : ℝ)..1, poolWeight P ρ x θ)) ≤ K * B :=
  p212e_sums_main P hP D k₀ L' hcop ρ hρ0 hρ1 qs K B hK hB
