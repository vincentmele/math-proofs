/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `LarsenShiftedCarmichael.p246u_kstar`, Prove2Me theorem 676debfb-1bf0-55d6-8c2f-b56e3c07fb0c
  https://prove2.me/theorems/676debfb-1bf0-55d6-8c2f-b56e3c07fb0c
Statement by vincentmele, published 2026-12-30 02:14 UTC.
Proof used: accepted submission 4284346f-c2b8-477a-b343-9224c4902aa4 by vincentmele,
  submitted 2026-12-30 02:37 UTC, accepted 2026-12-30 02:40 UTC;
  its module is `vendor/Proofs/Sol_LarsenShiftedCarmichael_p246u_kstar.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-30 02:14 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_kstar`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import P2MRelease.Close
import Proofs.Sol_LarsenShiftedCarmichael_p246u_kstar

namespace LarsenShiftedCarmichael

open Classical in
theorem p246u_kstar (α γ c₀ : ℝ) (hγα : γ < α) (hc₀ : 0 < c₀) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ x : ℝ, Real.exp 1 ≤ Real.log x → Real.log x ≤ y ^ γ →
    ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ Q, q ≡ 1 [MOD p] → y ^ α ≤ (p : ℝ)) →
    ∀ D : Finset ℕ, D.Nonempty → (∀ d ∈ D, Nat.Coprime d (∏ q ∈ Q, q)) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ c : ℕ, Nat.Coprime c (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) →
          ((D.filter fun d => d ≡ c [MOD ∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) ≤
            2 * D.card / Nat.totient (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) →
    ∀ k : ℕ, Nat.Coprime k (∏ q ∈ Q, q) → ∀ σ : ℤ, ∀ H : Subgroup (ZMod (∏ q ∈ Q, q))ˣ, H ≠ ⊤ →
      Odd H.index →
      ((D.filter fun d => ∃ u ∈ H, (u : ZMod (∏ q ∈ Q, q)) =
          ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod (∏ q ∈ Q, q))).card : ℝ) <
        c₀ * D.card / (Real.log x * Real.log (Real.log x)) := by
  p2m_close @P2MRelease.sol_LarsenShiftedCarmichael_p246u_kstar

end LarsenShiftedCarmichael
