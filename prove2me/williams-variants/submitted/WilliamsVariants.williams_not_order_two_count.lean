import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_WilliamsVariants_order_two_classification
import Theorems.Thm_WilliamsVariants_williams_root_class_23_count

open Classical in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
        ShuniaWilliams.IsWilliamsNumber n ∧ ¬ ShuniaWilliams.IsCarmichaelOfOrder 2 n)).card : ℝ) := by
  obtain ⟨c, hc, T₀, hT⟩ := WilliamsVariants.williams_root_class_23_count
  refine ⟨c, hc, T₀, fun T hT0 => (hT T hT0).trans ?_⟩
  refine Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right _ ?_))
  rintro n _ ⟨hW, -, -, p₀, hp₀, -, -, hrest⟩
  refine ⟨hW, fun h2 => ?_⟩
  have hS := ((WilliamsVariants.order_two_classification n hW).1).mp h2
  obtain ⟨p, hp, hne⟩ : ∃ p ∈ n.primeFactors, p ≠ p₀ := by
    by_contra hcon
    push_neg at hcon
    have hsing : n.primeFactors = {p₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hp₀, hcon⟩
    have hprod := Nat.prod_primeFactors_of_squarefree hW.2.1
    rw [hsing, Finset.prod_singleton] at hprod
    exact hW.2.2.2.1 (hprod ▸ Nat.prime_of_mem_primeFactors hp₀)
  exact (hrest p hp hne).2 (hS p hp)
