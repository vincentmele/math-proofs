/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.p211w_root_conclusion`, Prove2Me theorem a7676714-f90c-59aa-a93c-bc23c644580f
  https://prove2.me/theorems/a7676714-f90c-59aa-a93c-bc23c644580f
Statement by vincentmele, published 2026-12-24 19:30 UTC.
Proof used: accepted submission 2f4603eb-9000-476d-a5c7-865f2706118d by vincentmele,
  submitted 2026-12-24 19:30 UTC, accepted 2026-12-24 19:31 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_p211w_root_conclusion.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 19:30 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_p211w_root_conclusion`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211w_root_conclusion

namespace WilliamsVariants

theorem p211w_root_conclusion (n p₀ : ℕ) (hsq : Squarefree n) (hp₀ : p₀.Prime) (hp₀n : p₀ ∣ n)
    (hp₀mod : p₀ % 24 = 23) (hne : n ≠ p₀) (hM : n ≡ p₀ [MOD p₀ ^ 2 - 1])
    (hrest : ∀ p ∈ n.primeFactors, p ≠ p₀ → p % 24 = 11 ∧ (p ^ 2 - 1) / 2 ∣ n - p) :
    ShuniaWilliams.IsWilliamsNumber n ∧ n % 24 = 23 ∧ Odd n.primeFactors.card ∧
      ∃ p₁ ∈ n.primeFactors, p₁ % 24 = 23 ∧ (p₁ ^ 2 - 1) ∣ (n - p₁) ∧
        ∀ p ∈ n.primeFactors, p ≠ p₁ → p % 24 = 11 ∧ ¬ (p ^ 2 - 1) ∣ (n - p) := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211w_root_conclusion

end WilliamsVariants
