/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_cls_plus`, Prove2Me theorem 8120be28-0b0a-51dc-9c7e-d4289dfe7a14
  https://prove2.me/theorems/8120be28-0b0a-51dc-9c7e-d4289dfe7a14
Statement by vincentmele, published 2026-12-31 02:31 UTC.
Proof used: accepted submission aba32429-c552-45a9-9769-1194f54ccd9a by vincentmele,
  submitted 2026-12-31 02:39 UTC, accepted 2026-12-31 02:40 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_cls_plus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:31 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_cls_plus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_cls_plus

namespace LarsenShiftedCarmichael

theorem p246b_ab1_cls_plus (q g : ℕ) (hq : 0 < q) (hgodd : Odd g) (hgsq : Squarefree g)
    (S : Finset ℕ) (hSne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ q ∧ ¬ p ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ∀ p ∈ S, ℓ ≠ p)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 3 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a - 1) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * ∏ p ∈ S, p : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 3 ∧ Nat.Coprime ((c - 1) / 2) (W / 2) ∧
      jacobiSym (ε * ((g * ∏ p ∈ S, p : ℕ) : ℤ)) ((c - 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      ∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym (ε * ((g * ∏ p ∈ S, p : ℕ) : ℤ)) ℓ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_cls_plus

end LarsenShiftedCarmichael
