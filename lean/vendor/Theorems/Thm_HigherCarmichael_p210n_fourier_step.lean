/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Theorem `HigherCarmichael.p210n_fourier_step`, Prove2Me theorem 35279c1b-f3b5-53a9-ab84-6b4a1c27d72a
  https://prove2.me/theorems/35279c1b-f3b5-53a9-ab84-6b4a1c27d72a
Statement by vincentmele, published 2026-12-24 17:22 UTC.
Proof used: accepted submission 259936c9-f101-4bdb-abbe-8a073b1361dd by vincentmele,
  submitted 2026-12-24 17:28 UTC, accepted 2026-12-24 17:28 UTC;
  its module is `vendor/Proofs/Sol_HigherCarmichael_p210n_fourier_step.lean`.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This statement is dated 2026-12-24 17:22 UTC.)
Mechanical edits: this comment; two import lines added (`P2MRelease.Close` and the proof module); the
  single `sorry` replaced by `p2m_close @P2MRelease.sol_HigherCarmichael_p210n_fourier_step`. Otherwise the published
  preamble and formal statement, byte for byte.
-/
import Mathlib
import P2MRelease.Close
import Proofs.Sol_HigherCarmichael_p210n_fourier_step
open Real Filter
open scoped Topology

namespace HigherCarmichael

open Classical in
theorem p210n_fourier_step (M : ℕ) (hM : 2 ≤ M) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Coprime p M) (γ : ℝ) (hγ : 0 < γ) (m : ℕ) (δ : ℝ)
    (hm : 0 < m) (h2m : 2 * m ≤ S.card) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbig : Real.log (8 * M) ≤ 4 * γ ^ 2 * m)
    (hchern : Real.log (8 * M) ≤ δ ^ 2 * m / 3)
    (hgap :
        let toUnit : ℕ → (ZMod M)ˣ :=
          fun p => if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1
        let D : Subgroup (ZMod M)ˣ := Subgroup.closure (toUnit '' (S : Set ℕ))
        ∀ ψ : D →* ℂˣ, ψ ≠ 1 →
          (S.card : ℝ) * γ ≤
            ∑ p : S, |Complex.arg (((ψ (⟨toUnit p.1,
              Subgroup.subset_closure ⟨p.1, p.2, rfl⟩⟩ : D)) : ℂˣ) : ℂ)| / (2 * Real.pi)) :
    ∃ F : Finset (Finset ℕ), (∀ B ∈ F, B ⊆ S ∧ ∏ p ∈ B, p ≡ 1 [MOD M] ∧
        (1 - δ) * m ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ (1 + δ) * m) ∧
      ((S.card : ℝ) / m) ^ ((1 - δ) * m) / (2 * M) ≤ (F.card : ℝ) := by
  p2m_close @P2MRelease.sol_HigherCarmichael_p210n_fourier_step

end HigherCarmichael
