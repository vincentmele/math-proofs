/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246x_f12a`, Prove2Me theorem 6ee713cc-3b23-5f87-9f6c-5834c084801e
  https://prove2.me/theorems/6ee713cc-3b23-5f87-9f6c-5834c084801e
Statement by vincentmele, published 2026-12-30 00:33 UTC.
Proof used: accepted submission f897a514-6801-492a-9efe-7a6223cdea7e by vincentmele,
  submitted 2026-12-30 00:42 UTC, accepted 2026-12-30 00:44 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246x_f12a.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 00:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_f12a`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246x_f12a

namespace LarsenShiftedCarmichael

open Classical in
theorem p246x_f12a {G₁ G₂ G₃ H : Type} [CommGroup G₁] [CommGroup G₂] [CommGroup G₃] [CommGroup H]
    [Fintype G₁] [Fintype G₂] [Fintype G₃] [Fintype H] {ι : Type} (P : Finset ι)
    (a : ι → G₁ × G₂ × G₃ × H) (lam : ℝ) (J m₁ n m : ℕ) (D R η δ : ℝ)
    (hm₁ : ∀ g : G₁ × G₂ × G₃ × H, g.2.1 = 1 → g ^ m₁ = 1)
    (hcop : Nat.Coprime (Fintype.card G₂) m₁)
    (hn : 1 ≤ n) (hnP : n ≤ P.card) (hD : 1 ≤ D) (hR : 1 ≤ R) (hnDη : (n : ℝ) / D + η ≤ 1)
    (hlamR : 4 * (n : ℝ) * m₁ * R ≤ lam ^ 2)
    (hNC : ∀ ξ : G₂ →* ℂ, ξ ≠ 1 → ∀ s : ℕ, s.Prime → (s : ℝ) < R → ξ ^ s = 1 →
      (P.card : ℝ) ≤ D * ((P.filter fun p => ξ (a p).2.1 ≠ 1).card : ℝ))
    (hCov : ∀ S : Finset G₂, R * (S.card : ℝ) ≤ Fintype.card G₂ →
      (((P.powersetCard n).filter fun T => (∏ p ∈ T, (a p).2.1) ∈ S).card : ℝ) ≤
        η * (P.card.choose n : ℝ))
    (hmJ : m ≤ J) (hcosm : Real.cos (1 / (2 * lam ^ 2)) ^ m ≤ Real.exp (-lam ^ 5))
    (hδ : (Fintype.card (G₁ × G₂ × G₃ × H) : ℝ) * (J.choose m : ℝ) * (1 - 1 / D) ^ (J - m) ≤ δ) :
    ∃ 𝔊 : Finset (Finset ι), (∀ P₀ ∈ 𝔊, P₀ ⊆ P ∧ P₀.card = J) ∧
      (1 - δ) * ((P.powersetCard J).card : ℝ) ≤ (𝔊.card : ℝ) ∧
      ∀ P₀ ∈ 𝔊, ∀ χ : (G₁ × G₂ × G₃ × H) →* ℂ, (∃ x : G₂, χ (1, x, 1, 1) ≠ 1) →
        ∏ p ∈ P₀, ‖1 + χ (a p)‖ / 2 ≤ Real.exp (-lam ^ 5) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246x_f12a

end LarsenShiftedCarmichael
