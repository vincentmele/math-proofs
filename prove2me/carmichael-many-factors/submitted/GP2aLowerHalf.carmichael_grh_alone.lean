import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_compactness_uniform
import Theorems.Thm_GP2aLowerHalf_grh_alone_near_point

open GP2aLowerHalf

/-- `C♭_k(x; β) ≤ C_k(x)`: dropping the condition `λ(n) ≤ x^β` only enlarges the set. -/
theorem p244h_flat_le_count (k : ℕ) (x β : ℝ) : carmichaelCountFlat k x β ≤ carmichaelCount k x := by
  unfold carmichaelCountFlat carmichaelCount
  have hfin : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x}.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset fun n hn => Set.mem_Iic.2 (Nat.le_floor hn.2.2)
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
      (carmLambda n : ℝ) ≤ x ^ β} ⊆
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x} :=
    fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

/-- Theorem 1.3: from the step near a point (with `β = 1`) and the compactness lemma. -/
theorem solution (hGRH : ABCarmichael.GRHStatement)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (1 - 1 / (2 * nu k x) - ε) ≤ carmichaelCount k x := by
  refine compactness_uniform I hI (fun ν => 1 - 1 / (2 * ν)) ?_ ε hε
  intro ν₀ hν₀ ε' hε'
  obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := grh_alone_near_point hGRH ν₀ (hIsub hν₀) ε' hε' 1 one_pos
  exact ⟨a, b, ha, hb, x₀, fun x hx k hk => (hx₀ x hx k hk.1).trans (p244h_flat_le_count k x 1)⟩
