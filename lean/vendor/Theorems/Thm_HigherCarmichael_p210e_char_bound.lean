/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210e_char_bound`, Prove2Me theorem a25236fc-a4f7-5f93-a2b8-83803a14ddcf
  https://prove2.me/theorems/a25236fc-a4f7-5f93-a2b8-83803a14ddcf
Statement by vincentmele, published 2026-12-24 17:08 UTC.
Proof used: accepted submission f662f4e8-aaf9-43ad-aaa0-a9195337ed43 by vincentmele,
  submitted 2026-12-24 17:09 UTC, accepted 2026-12-24 17:11 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210e_char_bound.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:08 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210e_char_bound`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210e_char_bound

namespace HigherCarmichael

theorem p210e_char_bound
    {A M : ℕ} [NeZero A] [NeZero M] (hAM : A ∣ M) (hA : 0 < A)
    (H : Subgroup (ZMod M)ˣ)
    (hHdef : H = (Subgroup.closure ({(-1 : (ZMod A)ˣ)} : Set (ZMod A)ˣ)).comap
      (ZMod.unitsMap hAM))
    (X r0 : ℝ) (hX : 10 ≤ X) (hr0nonneg : 0 ≤ r0) (hr0lt : r0 < 1)
    (Csum : ℝ) (hCsum_nonneg : 0 ≤ Csum)
    (hCsum : ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ ≠ 1 → ∀ x : ℝ, 10 ≤ x →
      ‖∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, χ p‖ ≤
        Csum * (Real.sqrt x * Real.log (m * x)))
    (P : Finset ℕ) (hNpos_nat : 0 < P.card) (hPcop : ∀ p ∈ P, Nat.Coprime p M)
    (hPprog : ∀ p ∈ P, p ∈ ((Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime).filter
      (fun p => p % A = A - 1))
    (hPH : ∀ p (hp : p ∈ P), ZMod.unitOfCoprime p (hPcop p hp) ∈ H)
    (T : Finset ↥P)
    (hTcard : (P.card : ℝ) / 2 ≤ (T.card : ℝ))
    (hsmallE : 3 * Csum * (Real.sqrt X * Real.log (M * X)) ≤
      ((T.image Subtype.val).card : ℝ) * (1 - r0) ^ 2 / 2) :
    let a : ↥P → (ZMod M)ˣ := fun p => ZMod.unitOfCoprime p.1 (hPcop p.1 p.2)
    ((Subgroup.closure (a '' (T : Set ↥P))).relIndex H : ℝ) ≤
        (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (P.card : ℝ)) ∧
    (Nat.card {φ : AddChar (Additive ↥(Subgroup.closure (a '' (T : Set ↥P)))) ℂ //
        (∑ p ∈ T, if hp : p ∈ T then
            ‖(1 : ℂ) - φ (Additive.ofMul
              (⟨a p, Subgroup.subset_closure ⟨p, hp, rfl⟩⟩ :
                ↥(Subgroup.closure (a '' (T : Set ↥P)))))‖
          else 0) / (T.card : ℝ) ≤ r0} : ℝ) ≤
        (16 / (1 - r0) ^ 2) * X / ((A.totient : ℝ) * (P.card : ℝ)) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210e_char_bound

end HigherCarmichael
