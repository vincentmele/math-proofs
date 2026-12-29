/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `WilliamsVariants.p211w_sign_class`, Prove2Me theorem 9dba04d8-5155-5f2a-ac9f-05a176d2c726
  https://prove2.me/theorems/9dba04d8-5155-5f2a-ac9f-05a176d2c726
Statement by vincentmele, published 2026-12-24 19:32 UTC.
Proof used: accepted submission 791c3c90-81ab-463b-a713-c49e7e408d09 by vincentmele,
  submitted 2026-12-24 19:32 UTC, accepted 2026-12-24 19:32 UTC;
  its module is `vendor/Proofs/Sol_WilliamsVariants_p211w_sign_class.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 19:32 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_WilliamsVariants_p211w_sign_class`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_WilliamsVariants_p211w_sign_class

namespace WilliamsVariants

theorem p211w_sign_class
    (U : Finset ℕ) (q : ℕ → ℕ) (m t : ℕ)
    (hne : U.Nonempty)
    (hmod : ∀ u ∈ U, u % 24 = 11)
    (hq : ∀ u ∈ U, q u = 1 ∨ ((q u).Prime ∧ 3 < q u ∧ q u ∣ u + 1 ∧ ¬ (q u) ^ 2 ∣ u + 1))
    (hsign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1))
    (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (hum : ∀ u ∈ U, u % m = t % m) :
    let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
    let L : ℕ := U.lcm d
    ∃ g : ℕ,
      g % 48 = 47 ∧
      g % m = t % m ∧
      (∀ u ∈ U, g ≡ u [MOD d u / 2]) ∧
      g ^ 2 ≡ 1 [MOD L] ∧
      Nat.Coprime g (2 * m * L) ∧
      Nat.Coprime L m := by
  p2m_close @P2MRelease.sol_WilliamsVariants_p211w_sign_class

end WilliamsVariants
