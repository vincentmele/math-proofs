/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246z_per_modulus`, Prove2Me theorem 643b8b5a-01d1-5bb1-87ab-c6f379de778f
  https://prove2.me/theorems/643b8b5a-01d1-5bb1-87ab-c6f379de778f
Statement by vincentmele, published 2026-12-30 03:19 UTC.
Proof used: accepted submission ad79a444-e790-4325-b3a3-531eede2ce85 by vincentmele,
  submitted 2026-12-30 03:19 UTC, accepted 2026-12-30 03:21 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246z_per_modulus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 03:19 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_per_modulus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246z_per_modulus

namespace LarsenShiftedCarmichael

open Classical in
theorem p246z_per_modulus (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) (J : ℕ) (hJ : 0 < J)
    (Bf : Finset ℕ → Finset ℕ) (hBf : ∀ T ∈ C.powersetCard J, Bf T ⊆ T)
    (k Hmax : ℕ) (hk4 : k % 4 = 2) (hCk : ∀ p ∈ C, Nat.Coprime p k)
    (hH : 2 ^ padicValNat 2 (Nat.totient k) ≤ Hmax) (hN : Hmax ^ 2 * J ^ 4 < C.card) :
    (∀ A ⊆ C, A.card ≤ J → ∀ τ : ℕ, Nat.Coprime τ k → ∃ s < Hmax, ∃ T : Fin s → Finset ℕ,
      (∀ i, T i ∈ C.powersetCard J) ∧ (∀ i i', i ≠ i' → Disjoint (T i) (T i')) ∧ (∀ i, Disjoint (T i) A) ∧
      ∃ m : ℕ, Odd m ∧ ((∏ p ∈ A, p) * ∏ i, ∏ p ∈ Bf (T i), p) ^ m ≡ τ ^ m [MOD k]) ∨
    (∃ q : ℕ, Odd q ∧ 1 < q ∧ q ∣ k ∧
      ((C.powersetCard J).filter (fun T => jacobiSym ((∏ p ∈ Bf T, p : ℕ) : ℤ) q ≠ 1)).card * J ^ 2 ≤
        C.card.choose J) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246z_per_modulus

end LarsenShiftedCarmichael
