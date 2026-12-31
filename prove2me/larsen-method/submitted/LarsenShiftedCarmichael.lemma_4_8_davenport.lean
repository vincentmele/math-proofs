import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_HigherCarmichael_davenport_bound
import Theorems.Thm_LarsenShiftedCarmichael_p246e_agp_count

namespace P257E3

/-- Part (i): every sequence of length `n ≥ λ²` has a nonempty subset with product `1`, from the
Banks--Pomerance form of the bound on the Davenport constant. -/
theorem part_one {A : Type} [CommGroup A] [Fintype A] (lam : ℕ)
    (hA : (Monoid.exponent A : ℝ) * (2 + Real.log (Fintype.card A)) ≤ (lam : ℝ) ^ 2) :
    ∀ (n : ℕ), lam ^ 2 ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1 := by
  intro n hn s
  apply HigherCarmichael.davenport_bound n _ s
  have hn' : ((lam ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have hexp : (0 : ℝ) ≤ (Monoid.exponent A : ℝ) := Nat.cast_nonneg _
  have : (Monoid.exponent A : ℝ) * (1 + Real.log (Fintype.card A)) ≤
      (Monoid.exponent A : ℝ) * (2 + Real.log (Fintype.card A)) :=
    mul_le_mul_of_nonneg_left (by linarith) hexp
  linarith

end P257E3

open Classical in
theorem solution {A : Type} [CommGroup A] [Fintype A] (lam : ℕ) (hlam : 2 ≤ lam)
    (hA : (Monoid.exponent A : ℝ) * (2 + Real.log (Fintype.card A)) ≤ (lam : ℝ) ^ 2) :
    (∀ (n : ℕ), lam ^ 2 ≤ n → ∀ s : Fin n → A, ∃ I : Finset (Fin n), I.Nonempty ∧ ∏ i ∈ I, s i = 1) ∧
    (∀ (n : ℕ), 2 * lam ^ 2 ≤ n → ∀ s : Fin n → A,
      (2 : ℝ) ^ n / (n : ℝ) ^ (lam ^ 2 + 1) ≤
        ((((Finset.univ : Finset (Fin n)).powerset.filter fun I => ∏ i ∈ I, s i = 1).card : ℕ) : ℝ)) :=
  ⟨P257E3.part_one lam hA,
    LarsenShiftedCarmichael.p246e_agp_count (lam ^ 2) (P257E3.part_one lam hA)⟩
