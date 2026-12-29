/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `NearCubicPrimality.uniform_character_prime_count`, Prove2Me theorem 3faa251d-94bd-5d76-b22c-6dbba600cdfb
  https://prove2.me/theorems/3faa251d-94bd-5d76-b22c-6dbba600cdfb
Statement by Chengu Wang, published 2026-12-20 07:28 UTC.
Proof used: accepted submission 47166142-465c-4ecf-9a91-70c44c56d473 by Chengu Wang,
  submitted 2026-12-20 07:38 UTC, accepted 2026-12-20 07:48 UTC;
  its module is `vendor/Proofs/Sol_NearCubicPrimality_uniform_character_prime_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-20 07:28 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_prime_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Definitions.Def_NearCubicPrimality_Parameters
import P2MRelease.Close
import Proofs.Sol_NearCubicPrimality_uniform_character_prime_count

open NearCubicPrimality

theorem NearCubicPrimality.uniform_character_prime_count (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) (x : ℝ), 4 ≤ x →
      let P := (Finset.range (⌊x⌋₊+1)).filter (fun r : ℕ => Nat.Prime r ∧ x/2 < (r:ℝ) ∧ (r:ℝ) ≤ x)
      ‖(∑ r ∈ P, χ (r : ZMod M)) - (if χ = 1 then ((∫ v in x/2..x, (Real.log v)⁻¹ : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt x * Real.log ((M:ℝ)*x) := by p2m_close @P2MRelease.sol_NearCubicPrimality_uniform_character_prime_count
