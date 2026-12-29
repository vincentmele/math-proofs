/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_4_2_fundamental_lemma`, Prove2Me theorem b930f034-1d60-535b-afeb-69df87048dcd
  https://prove2.me/theorems/b930f034-1d60-535b-afeb-69df87048dcd
Statement by vincentmele, published 2026-12-26 20:33 UTC.
Proof used: accepted submission 168f24d3-3591-4dec-9368-d9fad05282fa by vincentmele,
  submitted 2026-12-27 02:17 UTC, accepted 2026-12-27 02:19 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_4_2_fundamental_lemma.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:33 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_2_fundamental_lemma`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_4_2_fundamental_lemma

namespace L2MinusVanishing

theorem lemma_4_2_fundamental_lemma (κ α A₁ A₂ A₀' U : ℝ) (C₀ K : ℝ → ℝ)
    (hκ : 0 < κ) (hα : 0 < α) (hα1 : α ≤ 1) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA₀' : 1 ≤ A₀')
    (hU : 1 ≤ U) :
    ∃ C : ℝ, ∀ (A : Multiset ℤ) (P : Set ℕ) (ω : ℕ → ℝ) (X L : ℝ),
      1 < X → 1 ≤ L → VanishesOff P ω → Omega1 ω A₁ → Omega2 ω κ A₂ → CondR0 A P ω X L A₀' →
      (∀ U' : ℝ, 1 ≤ U' → 0 < C₀ U' ∧ CondR1 A P ω X κ α U' (C₀ U') (K U')) →
      ∀ z : ℝ, 2 ≤ z → z ≤ X →
        |(siftedCount A P z : ℝ) - X * sieveW ω z| ≤
          C * (X * sieveW ω z) *
            (Real.exp (-α * (Real.log X / Real.log z) *
                (Real.log (Real.log X / Real.log z) -
                  Real.log (Real.log (3 * (Real.log X / Real.log z))) - Real.log (κ / α) - 2)) +
              L * Real.log X ^ (-U)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_4_2_fundamental_lemma

end L2MinusVanishing
