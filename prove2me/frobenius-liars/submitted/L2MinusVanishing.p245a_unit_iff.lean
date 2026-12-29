import Mathlib
import Definitions.Def_L2MinusVanishing

theorem solution (p r : ℕ) (hp : p.Prime) (hr : r ≠ 0) (y : ZMod (p ^ r)) :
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
