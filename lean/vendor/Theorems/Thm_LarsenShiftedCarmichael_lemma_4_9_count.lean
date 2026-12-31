/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_4_9_count`, Prove2Me theorem d9621c19-2251-5251-ae61-0fc154899a46
  https://prove2.me/theorems/d9621c19-2251-5251-ae61-0fc154899a46
Statement by vincentmele, published 2026-12-29 18:20 UTC.
Proof used: accepted submission 0026a156-80e9-4e46-948a-2cea77182b67 by vincentmele,
  submitted 2026-12-29 19:44 UTC, accepted 2026-12-29 19:46 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_4_9_count.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:20 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_9_count`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_4_9_count

namespace LarsenShiftedCarmichael

open Classical in
theorem lemma_4_9_count {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] {ι : Type} (P : Finset ι)
    (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (hlam : 2 ≤ lam) (J J' : ℕ) (hJ : (J : ℝ) = lam ^ 10)
    (hJJ' : J ≤ J') (hJ'P : J' ≤ P.card) (g : G₁ × G₂ × G₃ × H) (hg : g.1 = 1 ∧ g.2.2.2 = 1)
    (𝔊 : Finset (Finset ι)) (hsub : ∀ P₀ ∈ 𝔊, P₀ ⊆ P ∧ P₀.card = J) (δ : ℝ)
    (hcard : (1 - δ) * ((P.powersetCard J).card : ℝ) ≤ (𝔊.card : ℝ))
    (hL15 : ∀ P₀ ∈ 𝔊, ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
      ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2 ≤ Real.exp (-lam ^ 5))
    (hF : ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∀ x : G₂, χ (1, x, 1, 1) = 1) → (∃ x : G₃, χ (1, 1, x, 1) ≠ 1) →
      ∀ p ∈ P, ‖1 + χ (a p)‖ / 2 ≤ Real.cos (1 / (2 * lam ^ 2)))
    (hM2 : ∀ (m : ℕ) (b : Fin m → G₁ × H), 2 * lam ^ 2 ≤ (m : ℝ) →
      (2 : ℝ) ^ m / (m : ℝ) ^ (lam ^ 2 + 1) ≤
        (((Finset.univ : Finset (Fin m)).powerset.filter fun T => ∏ i ∈ T, b i = 1).card : ℝ)) :
    (((P.powersetCard J').filter fun Ps =>
        (Finset.card (Finset.univ : Finset G₂) * Finset.card (Finset.univ : Finset G₃) : ℝ)⁻¹ *
            ((2 : ℝ) ^ J' / (J' : ℝ) ^ (lam ^ 2 + 1)) -
          (2 : ℝ) ^ J' * (Real.exp (-lam ^ 5) + Real.cos (1 / (2 * lam ^ 2)) ^ J') >
        (((Ps.powerset.filter fun T => ∏ p ∈ T, a p = g).card : ℕ) : ℝ)).card : ℝ) ≤
      δ * ((P.powersetCard J').card : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_4_9_count

end LarsenShiftedCarmichael
