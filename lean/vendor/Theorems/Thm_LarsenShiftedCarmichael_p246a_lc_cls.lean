/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246a_lc_cls`, Prove2Me theorem 68c8d924-df44-5d2e-970b-b335e489dcbf
  https://prove2.me/theorems/68c8d924-df44-5d2e-970b-b335e489dcbf
Statement by vincentmele, published 2026-12-30 19:11 UTC.
Proof used: accepted submission 93cb76d5-6434-474b-bbd3-db7e01833914 by vincentmele,
  submitted 2026-12-30 19:22 UTC, accepted 2026-12-30 19:24 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246a_lc_cls.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 19:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_cls`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246a_lc_cls

namespace LarsenShiftedCarmichael

theorem p246a_lc_cls (q g p₁ : ℕ) (hq : 0 < q) (hgodd : Odd g) (hgsq : Squarefree g)
    (hp₁ : p₁.Prime) (hp5 : 5 ≤ p₁) (hp₁q : ¬ p₁ ∣ q) (hp₁g : ¬ p₁ ∣ g)
    (L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ 5 ≤ ℓ ∧ ¬ ℓ ∣ q ∧ ¬ ℓ ∣ g ∧ ℓ ≠ p₁)
    (a : ℤ) (ha : Int.gcd a (Nat.lcm q 4) = 1) (ha4 : a ≡ 1 [ZMOD 4])
    (ha1 : ∀ ℓ ∈ q.primeFactors, ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ a + 1) :
    ∃ W c : ℕ, 0 < W ∧ (8 * ((g * p₁ : ℕ) : ℤ) ∣ (W : ℤ)) ∧ q ∣ W ∧ Nat.Coprime c W ∧
      c % 4 = 1 ∧ Nat.Coprime ((c + 1) / 2) (W / 2) ∧
      jacobiSym ((g * p₁ : ℕ) : ℤ) ((c + 1) / 2) = 1 ∧ (c : ℤ) ≡ a [ZMOD q] ∧
      ∀ ℓ ∈ L, ℓ ∣ W ∧ jacobiSym (c : ℤ) ℓ = jacobiSym (g : ℤ) ℓ := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_cls

end LarsenShiftedCarmichael
