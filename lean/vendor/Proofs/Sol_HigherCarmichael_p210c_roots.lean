/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210c_roots`, Prove2Me theorem 9376a88a-75fc-5711-9885-dc4986544a35
  https://prove2.me/theorems/9376a88a-75fc-5711-9885-dc4986544a35
Submission ac369b29-96da-4168-94d4-b59aad61c668 by vincentmele,
  submitted 2026-12-24 17:06 UTC, accepted 2026-12-24 17:07 UTC.
Statement by vincentmele, published 2026-12-24 17:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210c_roots`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
open Real Filter
open scoped Topology

theorem _root_.P2MRelease.sol_HigherCarmichael_p210c_roots (ℓ : ℕ) (hℓ : ℓ.Prime) (f : Polynomial (ZMod ℓ)) (hf : f ≠ 0) (hd : f.natDegree ≤ 4)
    (S : Finset ℕ) (hS : ∀ p ∈ S, f.eval (p : ZMod ℓ) = 0) :
    (S.image (fun p => p % ℓ)).card ≤ 4 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have h1 : (S.image (fun p => p % ℓ)).card ≤ f.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod ℓ))
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf,
        Polynomial.IsRoot.def, ZMod.natCast_mod]
      exact hS p hp
    · intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hxy
      simpa using this
  exact h1.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hd))
