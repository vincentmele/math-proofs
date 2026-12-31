/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_9_5_split`, Prove2Me theorem 4e07d3e1-cbf9-52ca-94b8-fca7c9c8e253
  https://prove2.me/theorems/4e07d3e1-cbf9-52ca-94b8-fca7c9c8e253
Statement by vincentmele, published 2026-12-29 18:23 UTC.
Proof used: accepted submission 4532574b-7e95-4580-9448-717cc06bb090 by vincentmele,
  submitted 2026-12-29 23:36 UTC, accepted 2026-12-29 23:37 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_9_5_split.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-29 18:23 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_5_split`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_9_5_split

namespace LarsenShiftedCarmichael

theorem lemma_9_5_split (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ η₀ x₀ : ℝ, 0 < η₀ ∧ ∀ c : ℕ, Nat.Coprime c W → c % 4 = 3 → Nat.Coprime ((c - 1) / 2) (W / 2) →
      jacobiSym v ((c - 1) / 2) = 1 → ∀ x : ℝ, x₀ ≤ x →
        η₀ * x / Real.log x ^ ((3 : ℝ) / 2) ≤
          ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
            ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p - 1) / 2 → jacobiSym v ℓ = 1}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_5_split

end LarsenShiftedCarmichael
