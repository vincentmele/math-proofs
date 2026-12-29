import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

open GP2aLowerHalf

/-- The general form of Lemma 8.3: for any counting function `F`, lower bounds near every point of a compact set `I`
give a lower bound uniform on `I` (a finite subcover). -/
theorem solution (F : ℕ → ℝ → ℝ) (I : Set ℝ) (hI : IsCompact I) (f : ℝ → ℝ)
    (hloc : ∀ ν₀ ∈ I, ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < ν₀ ∧ ν₀ < b ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ k : ℕ, nu k x ∈ Set.Ioo a b ∩ I → x ^ (f (nu k x) - ε) ≤ F k x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I → x ^ (f (nu k x) - ε) ≤ F k x := by
  choose! a b hab hba x₀ hx₀ using fun ν₀ (h : ν₀ ∈ I) => hloc ν₀ h ε hε
  obtain ⟨t, ht⟩ := hI.elim_finite_subcover (fun ν : I => Set.Ioo (a ν) (b ν)) (fun _ => isOpen_Ioo)
    (fun ν hν => Set.mem_iUnion.2 ⟨⟨ν, hν⟩, hab ν hν, hba ν hν⟩)
  refine ⟨∑ ν ∈ t, |x₀ ν|, fun x hx k hk => ?_⟩
  have hmem := ht hk
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨ν, hνt, hν⟩ := hmem
  refine hx₀ ν ν.2 x ?_ k ⟨hν, hk⟩
  calc x₀ ν ≤ |x₀ ν| := le_abs_self _
    _ ≤ ∑ ν ∈ t, |x₀ ν| := Finset.single_le_sum (f := fun i : I => |x₀ (i : ℝ)|) (fun i _ => abs_nonneg _) hνt
    _ ≤ x := hx
