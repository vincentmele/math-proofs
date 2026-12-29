/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_range_card`, Prove2Me theorem b0c84210-d2fc-53b9-89f7-ad5d4e6f7e57
  https://prove2.me/theorems/b0c84210-d2fc-53b9-89f7-ad5d4e6f7e57
Submission 5fccff48-bf55-40a0-8336-53a71c503297 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:55 UTC.
Statement by vincentmele, published 2026-12-27 01:21 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_range_card`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_range_card (N : ℕ) [NeZero N] (P : ZMod N → ZMod N → Prop)
    [DecidablePred fun ab : ℕ × ℕ => P (ab.1 : ZMod N) (ab.2 : ZMod N)]
    [DecidablePred fun xy : ZMod N × ZMod N => P xy.1 xy.2] :
    ((Finset.range N ×ˢ Finset.range N).filter fun ab : ℕ × ℕ => P (ab.1 : ZMod N) (ab.2 : ZMod N)).card =
      ((Finset.univ : Finset (ZMod N × ZMod N)).filter fun xy => P xy.1 xy.2).card := by
  apply Finset.card_bij (fun ab _ => ((ab.1 : ZMod N), (ab.2 : ZMod N)))
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.1 hab).2
  · intro ab hab ab' hab' h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab hab'
    simp only [Prod.mk.injEq] at h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hab.1.1, Nat.mod_eq_of_lt hab'.1.1] at h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hab.1.2, Nat.mod_eq_of_lt hab'.1.2] at h
    exact Prod.ext h.1 h.2
  · intro xy hxy
    refine ⟨(xy.1.val, xy.2.val), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      exact ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, by simpa using hxy⟩
    · simp
