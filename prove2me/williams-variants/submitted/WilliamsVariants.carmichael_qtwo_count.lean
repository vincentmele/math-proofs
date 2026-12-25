import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_WilliamsVariants
import Theorems.Thm_ShuniaWilliams_infinitely_many_williams_numbers
import Theorems.Thm_WilliamsVariants_s_number_properties

open WilliamsVariants in
open Classical in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      T ^ c ≤ (((Finset.range (⌊T⌋₊ + 1)).filter (fun n : ℕ =>
        ShuniaWilliams.IsCarmichael n ∧ IsQTwo n)).card : ℝ) := by
  obtain ⟨⟨c, hc, T₀, hT⟩, -⟩ := ShuniaWilliams.infinitely_many_williams_numbers
  refine ⟨c, hc, T₀, fun T hT0 => (hT T hT0).trans ?_⟩
  refine Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right _ ?_))
  intro n _ hC12
  have hS : IsSNumber n := ⟨hC12.1, hC12.2.1, hC12.2.2.1, fun p hp => (hC12.2.2.2 p hp).2⟩
  exact ⟨(s_number_properties n hS).2.1, (s_number_properties n hS).2.2.2.2⟩
