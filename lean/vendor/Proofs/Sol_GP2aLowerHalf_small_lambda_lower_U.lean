/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.small_lambda_lower_U`, Prove2Me theorem ad9a6ce7-e916-5709-b4b7-ba6443b44d23
  https://prove2.me/theorems/ad9a6ce7-e916-5709-b4b7-ba6443b44d23
Submission 2fb00dd6-64d2-4cfe-a5b0-61f2ee567c34 by vincentmele,
  submitted 2026-12-27 13:42 UTC, accepted 2026-12-27 13:45 UTC.
Statement by vincentmele, published 2026-12-27 02:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_small_lambda_lower_U`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_compactness_uniform_general
import Theorems.Thm_GP2aLowerHalf_p244h_flat_u_near_point

open GP2aLowerHalf

/-- Corollary 1.10(ii): the step near a point for `C♭` under GRH and Hypothesis U, and the general compactness lemma. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_small_lambda_lower_U (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU) (β : ℝ) (hβ : 0 < β)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioo (1 / 2) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ (nu k x - ε) ≤ carmichaelCountFlat k x β := by
  refine compactness_uniform_general (fun k x => carmichaelCountFlat k x β) I hI (fun ν => ν) ?_ ε hε
  intro ν₀ hν₀ ε' hε'
  obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := p244h_flat_u_near_point hGRH hU β hβ ν₀ (hIsub hν₀) ε' hε'
  exact ⟨a, b, ha, hb, x₀, fun x hx k hk => hx₀ x hx k hk.1⟩
