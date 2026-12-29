/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.cor_2_5`, Prove2Me theorem 70fecee6-2b97-58c0-9036-147c76ccab57
  https://prove2.me/theorems/70fecee6-2b97-58c0-9036-147c76ccab57
Statement by vincentmele, published 2026-12-26 20:13 UTC.
Proof used: accepted submission d57cddf4-17bd-4524-8469-05a9f7aa55bf by vincentmele,
  submitted 2026-12-27 02:29 UTC, accepted 2026-12-27 02:30 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_cor_2_5.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:13 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_cor_2_5`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_cor_2_5

namespace L2MinusVanishing

theorem cor_2_5 (n : ℕ) (hn : IsOddComposite n) :
    (n % 4 = 3 → 1 ≤ L2minus n) ∧
    (n % 3 = 2 → 1 ≤ L2minus n) ∧
    (n % 4 = 1 → (∃ p ∈ n.primeFactors, padicValNat 2 (p - 1) < sval n ∧
        ∃ j : ℕ, Nat.gcd (n + 1) (p ^ 2 - 1) = 2 ^ j) → L2minus n = 0) ∧
    (n % 4 = 1 → 3 ∣ n → L2minus n = 0) ∧
    (n % 12 = 1 → 7 ∣ n → L2minus n = 0) ∧
    (IsSquare n → L2minus n = 0) ∧
    (∀ p k : ℕ, p.Prime → 3 ≤ k → Odd k → n = p ^ k → (L2minus n : ℤ) = vP n p ∧ 0 < vP n p) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_cor_2_5

end L2MinusVanishing
