/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `GP2aLowerHalf.p244f_comb`, Prove2Me theorem f012d4c9-34ee-50a2-aa5f-d9ca2f1a336f
  https://prove2.me/theorems/f012d4c9-34ee-50a2-aa5f-d9ca2f1a336f
Statement by vincentmele, published 2026-12-27 12:58 UTC.
Proof used: accepted submission 4f4cb62c-04d7-4536-a593-91d1287919ce by vincentmele,
  submitted 2026-12-27 13:14 UTC, accepted 2026-12-27 13:15 UTC;
  its module is `vendor/Proofs/Sol_GP2aLowerHalf_p244f_comb.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-27 12:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_comb`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_GP2aLowerHalf_p244f_comb

namespace GP2aLowerHalf

theorem p244f_comb (Y : ℝ) {κ : ℕ} (qs : Fin κ → ℕ) (hqs : Function.Injective qs)
    (hqp : ∀ j, (qs j).Prime) (hqY : ∀ j, (qs j : ℝ) ≤ Y) (P' P₁ : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ (p : ℝ) ≤ Y) (hP₁ : ∀ p ∈ P₁, p.Prime ∧ Y < (p : ℝ))
    (hdisj : ∀ j, qs j ∉ P') (B₁ B : Finset ℕ) (I : Finset (Fin κ)) (hB₁ : B₁ ⊆ P₁) (hB : B ⊆ P') :
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors = B₁ ∪ B ∪ I.image qs ∧
    Squarefree ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)) ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors.card = B₁.card + B.card + I.card ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors ∩ P₁ = B₁ ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors ∩ P' = B ∧
    ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors.filter (fun p => p ∉ P₁ ∧ p ∉ P') =
      I.image qs ∧
    ∀ p ∈ ((∏ p ∈ B₁, p) * ((∏ p ∈ B, p) * ∏ j ∈ I, qs j)).primeFactors, p ∉ P₁ → (p : ℝ) ≤ Y := by
  p2m_close @P2MRelease.sol_GP2aLowerHalf_p244f_comb

end GP2aLowerHalf
