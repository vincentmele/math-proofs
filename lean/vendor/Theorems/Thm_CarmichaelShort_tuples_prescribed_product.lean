/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `CarmichaelShort.tuples_prescribed_product`, Prove2Me theorem 1128b439-e92b-5add-8b17-ccb16299b1de
  https://prove2.me/theorems/1128b439-e92b-5add-8b17-ccb16299b1de
Statement by vincentmele, published 2026-12-22 21:25 UTC.
Proof used: accepted submission 10c66c55-68ab-4200-91a6-8dc604212991 by vincentmele,
  submitted 2026-12-23 04:01 UTC, accepted 2026-12-23 04:03 UTC;
  its module is `vendor/Proofs/Sol_CarmichaelShort_tuples_prescribed_product.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-22 21:25 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_CarmichaelShort_tuples_prescribed_product`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_FCG_NumberTheory_Carmichael
import Definitions.Def_CarmichaelShort
import P2MRelease.Close
import Proofs.Sol_CarmichaelShort_tuples_prescribed_product
open Real Filter
open scoped Topology

namespace CarmichaelShort

theorem tuples_prescribed_product (Q : ℕ) (hQ : 2 ≤ Q) (X : ℝ) (P' : Finset ℕ)
    (hP' : ∀ p ∈ P', p.Prime ∧ ¬ p ∣ Q ∧ (p : ℝ) ≤ X)
    (k : ℕ) (qs : Fin k → ℕ) (hqi : Function.Injective qs)
    (hqs : ∀ j, (qs j).Prime ∧ ¬ qs j ∣ Q ∧ qs j ∉ P')
    (t₁ : ℝ) (ht₁ : 0 < t₁) (ht₁' : t₁ ≤ 1) (𝒳 : Finset (DirichletCharacter ℂ Q))
    (h𝒳1 : ∀ ϑ ∈ 𝒳, ϑ ≠ 1)
    (h𝒳 : ∀ ϑ : DirichletCharacter ℂ Q, ϑ ≠ 1 → ϑ ∉ 𝒳 → ‖∑ p ∈ P', ϑ (p : ZMod Q)‖ ≤ t₁ * P'.card)
    (h𝒳' : ∑ ϑ ∈ 𝒳, ∏ j, ‖(1 + ϑ (qs j : ZMod Q)) / 2‖ ≤ 1 / 8)
    (r s : ℕ) (hr : 1 ≤ r) (hs : 2 * r + 2 ≤ s) (hXr : X ^ r < Q)
    (ht : t₁ ^ (s - 2 - 2 * r) * ((Nat.totient Q : ℝ) * r.factorial / (P'.card : ℝ) ^ r) ≤ 1 / 8)
    (hsN : (s : ℝ) ^ 2 ≤ P'.card) (g : ℤ) (hg : IsCoprime g (Q : ℤ)) :
    ∃ ps : Fin s → ℕ, Function.Injective ps ∧ (∀ i, ps i ∈ P') ∧
      ∃ I : Finset (Fin k), ((((∏ i, ps i) * ∏ j ∈ I, qs j : ℕ) : ℤ) : ZMod Q) = (g : ZMod Q) := by
  p2m_close @P2MRelease.sol_CarmichaelShort_tuples_prescribed_product

end CarmichaelShort
