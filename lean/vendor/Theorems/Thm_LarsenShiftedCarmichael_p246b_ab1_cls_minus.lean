/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246b_ab1_cls_minus`, Prove2Me theorem d22dc617-548b-5616-bf10-646b61d5a117
  https://prove2.me/theorems/d22dc617-548b-5616-bf10-646b61d5a117
Statement by vincentmele, published 2026-12-31 02:32 UTC.
Proof used: accepted submission de58cf8e-8527-4282-8151-fb13262aa5e5 by vincentmele,
  submitted 2026-12-31 02:40 UTC, accepted 2026-12-31 02:41 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246b_ab1_cls_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-31 02:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_cls_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246b_ab1_cls_minus

namespace LarsenShiftedCarmichael

theorem p246b_ab1_cls_minus (q g p₁ : ℕ) (hq : 0 < q) (hgodd : Odd g) (hgsq : Squarefree g)
    (hp₁ : p₁.Prime) (hp5 : 5 ≤ p₁) (hp₁q : ¬ p₁ ∣ q) (hp₁g : ¬ p₁ ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ℓ ≠ p₁)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 1 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a + 1) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * p₁ : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 1 ∧ Nat.Coprime ((c + 1) / 2) (W / 2) ∧
      jacobiSym (ε * ((g * p₁ : ℕ) : ℤ)) ((c + 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      ∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym (ε * (g : ℤ)) ℓ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_cls_minus

end LarsenShiftedCarmichael
