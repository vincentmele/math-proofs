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
