/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_lemma_4_6`, Prove2Me theorem 521d2668-d6bd-5ba9-9266-20988ed0ff3d
  https://prove2.me/theorems/521d2668-d6bd-5ba9-9266-20988ed0ff3d
Statement by vincentmele, published 2026-12-30 03:21 UTC.
Proof used: accepted submission acb8e911-bdc2-415c-ac49-27827ddf8131 by vincentmele,
  submitted 2026-12-30 03:21 UTC, accepted 2026-12-30 03:24 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_lemma_4_6.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:21 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_lemma_4_6`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_lemma_4_6

namespace LarsenShiftedCarmichael

open Classical in
theorem p246z_lemma_4_6 (x z : ℝ) (t J a j Hmax M : ℕ) (C K : Finset ℕ) (Bf : Finset ℕ → Finset ℕ)
    (hx : 8 ≤ x) (hz : 1 ≤ z) (hxz : x < z ^ (t + 1))
    (hC : ∀ p ∈ C, p.Prime ∧ x < p) (hJ : 0 < J) (hJN : J ≤ C.card)
    (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T ∧ a ≤ (Bf T).card ∧ ∏ p ∈ Bf T, p ≤ M)
    (hK : ∀ k ∈ K, (k : ℝ) ≤ x ∧ k % 4 = 2 ∧ (∀ p : ℕ, p.Prime → p ∣ k / 2 → z < p) ∧
      2 ^ padicValNat 2 (Nat.totient k) ≤ Hmax)
    (hN : Hmax ^ 2 * J ^ 4 < C.card) (hj : 1 ≤ j) (hjJ : 4 * j ≤ J ^ 2)
    (hM4 : (M : ℝ) ^ 4 ≤ (z / 2) ^ j)
    (hM2 : 32 * ((j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < (M : ℝ) ^ 2)
    (hRj : 16 * (2 * (j : ℝ) * Real.log x ^ 3 * ((j * t + 1 : ℕ) : ℝ) ^ t) ^ j < ((C.card : ℝ) / J) ^ a) :
    ∃ E ⊆ K, (E.card : ℝ) ≤ x / Real.log x ^ 2 ∧ ∀ k ∈ K, k ∉ E →
      ∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k → ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
        (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
        ∃ m : ℕ, Odd m ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ m ≡ τ ^ m [MOD k] := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_lemma_4_6

end LarsenShiftedCarmichael
