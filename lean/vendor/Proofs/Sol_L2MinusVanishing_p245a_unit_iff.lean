/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245a_unit_iff`, Prove2Me theorem 3499c62d-2574-5619-9acb-07d4b534f292
  https://prove2.me/theorems/3499c62d-2574-5619-9acb-07d4b534f292
Submission d6af2249-8216-4272-ab23-a3337a6abd28 by vincentmele,
  submitted 2026-12-27 01:46 UTC, accepted 2026-12-27 01:49 UTC.
Statement by vincentmele, published 2026-12-27 01:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:49 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245a_unit_iff`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245a_unit_iff (p r : ℕ) (hp : p.Prime) (hr : r ≠ 0) (y : ZMod (p ^ r)) :
    IsUnit y ↔ ZMod.castHom (dvd_pow_self p hr) (ZMod p) y ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    exact (h.map (ZMod.castHom (dvd_pow_self p hr) (ZMod p))).ne_zero
  · intro h
    have e1 : ZMod.castHom (dvd_pow_self p hr) (ZMod p) y = ((y.val : ℕ) : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      rw [map_natCast]
    rw [e1] at h
    have h2 : ¬ p ∣ y.val := fun hd => h ((ZMod.natCast_eq_zero_iff _ _).2 hd)
    have h3 : Nat.Coprime y.val (p ^ r) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 h2).symm
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val y]
    exact (ZMod.isUnit_iff_coprime _ _).2 h3
