/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.lemma_9_5_split_minus`, Prove2Me theorem fdcbbda4-56f9-5011-a5e2-dbda91645880
  https://prove2.me/theorems/fdcbbda4-56f9-5011-a5e2-dbda91645880
Statement by vincentmele, published 2026-12-30 17:58 UTC.
Proof used: accepted submission 7d21703e-b118-44d5-9f90-7bc70e0e41ab by vincentmele,
  submitted 2026-12-30 18:23 UTC, accepted 2026-12-30 18:26 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_lemma_9_5_split_minus.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 17:58 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_5_split_minus`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_lemma_9_5_split_minus

namespace LarsenShiftedCarmichael

theorem lemma_9_5_split_minus (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∃ η₀ x₀ : ℝ, 0 < η₀ ∧ ∀ c : ℕ, Nat.Coprime c W → c % 4 = 1 → Nat.Coprime ((c + 1) / 2) (W / 2) →
      jacobiSym v ((c + 1) / 2) = 1 → ∀ x : ℝ, x₀ ≤ x →
        η₀ * x / Real.log x ^ ((3 : ℝ) / 2) ≤
          ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
            ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → jacobiSym v ℓ = 1}.ncard : ℝ) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_5_split_minus

end LarsenShiftedCarmichael
