/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.compactness_uniform_general`, Prove2Me theorem 948db423-41c0-5c4e-8a4c-016a6aaabfd9
  https://prove2.me/theorems/948db423-41c0-5c4e-8a4c-016a6aaabfd9
Submission b377ff55-21de-42f9-ba40-5d112fdfe240 by vincentmele,
  submitted 2026-12-27 02:37 UTC, accepted 2026-12-27 02:39 UTC.
Statement by vincentmele, published 2026-12-27 02:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 02:39 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_compactness_uniform_general`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf

open GP2aLowerHalf

/-- The general form of Lemma 8.3: for any counting function `F`, lower bounds near every point of a compact set `I`
give a lower bound uniform on `I` (a finite subcover). -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_compactness_uniform_general (F : ℕ → ℝ → ℝ) (I : Set ℝ) (hI : IsCompact I) (f : ℝ → ℝ)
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
