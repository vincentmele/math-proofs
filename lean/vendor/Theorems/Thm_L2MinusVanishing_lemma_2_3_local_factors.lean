/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `L2MinusVanishing.lemma_2_3_local_factors`, Prove2Me theorem 6f4210fc-a96c-56f6-a54a-1515a89dc0ad
  https://prove2.me/theorems/6f4210fc-a96c-56f6-a54a-1515a89dc0ad
Statement by vincentmele, published 2026-12-26 20:11 UTC.
Proof used: accepted submission 27e4af36-587d-4fec-888c-ba1c342fbffc by vincentmele,
  submitted 2026-12-27 02:05 UTC, accepted 2026-12-27 02:06 UTC;
  its module is `vendor/Proofs/Sol_L2MinusVanishing_lemma_2_3_local_factors.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-26 20:11 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_2_3_local_factors`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import P2MRelease.Close
import Proofs.Sol_L2MinusVanishing_lemma_2_3_local_factors

namespace L2MinusVanishing

theorem lemma_2_3_local_factors (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    (0 < uP n p ↔ sval n < padicValNat 2 (p - 1) ∨
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ Nat.gcd (n + 1) (p - 1)) ∧
    (0 < vP n p ↔ padicValNat 2 (p - 1) = sval n ∨
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ Nat.gcd (n + 1) (p + 1)) := by
  p2m_close @P2MRelease.sol_L2MinusVanishing_lemma_2_3_local_factors

end L2MinusVanishing
