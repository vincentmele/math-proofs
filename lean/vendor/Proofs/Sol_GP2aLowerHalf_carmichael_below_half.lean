/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.carmichael_below_half`, Prove2Me theorem fa574581-3ae1-512e-b3c4-e62681fcb456
  https://prove2.me/theorems/fa574581-3ae1-512e-b3c4-e62681fcb456
Submission d27217a8-efeb-46f3-91cd-7e2543fe020d by vincentmele,
  submitted 2026-12-27 14:16 UTC, accepted 2026-12-27 14:19 UTC.
Statement by vincentmele, published 2026-12-27 02:20 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 14:19 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_carmichael_below_half`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_compactness_uniform
import Theorems.Thm_GP2aLowerHalf_below_half_near_point

open GP2aLowerHalf

/-- Theorem 1.8: from the step near a point and the compactness lemma. -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_carmichael_below_half (hGRH : ABCarmichael.GRHStatement) (hU : HypothesisU)
    (I : Set ℝ) (hI : IsCompact I) (hIsub : I ⊆ Set.Ioc (1 / 3) (1 / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∀ k : ℕ, nu k x ∈ I →
      x ^ ((3 * nu k x - 1) / (2 * nu k x) - ε) ≤ carmichaelCount k x := by
  refine compactness_uniform I hI (fun ν => (3 * ν - 1) / (2 * ν)) ?_ ε hε
  intro ν₀ hν₀ ε' hε'
  obtain ⟨a, b, ha, hb, x₀, hx₀⟩ := below_half_near_point hGRH hU ν₀ (hIsub hν₀) ε' hε'
  exact ⟨a, b, ha, hb, x₀, fun x hx k hk => hx₀ x hx k hk.1⟩
