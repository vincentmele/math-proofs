import Mathlib
import Definitions.Def_L2MinusVanishing

theorem solution (p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hr : r ≠ 0) (y : ZMod (p ^ r)) (hy : IsUnit y)
    (hsq : IsSquare (ZMod.castHom (dvd_pow_self p hr) (ZMod p) y)) : IsSquare y := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s0, hs0⟩ := hsq
  set z : ℤ := (y.val : ℤ) with hz
  have hyz : y = (z : ZMod (p ^ r)) := by
    haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
    simp [hz]
  have hπy : ZMod.castHom (dvd_pow_self p hr) (ZMod p) y = (z : ZMod p) := by
    rw [hyz, map_intCast]
  set s : ℤ := (s0.val : ℤ) with hs
  have hss : ((s : ℤ) : ZMod p) = s0 := by simp [hs]
  have hdvd : (p : ℤ) ∣ s ^ 2 - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hss, ← hπy, hs0]; ring
  have hy0 : s0 ≠ 0 := by
    intro h0
    have := (hy.map (ZMod.castHom (dvd_pow_self p hr) (ZMod p))).ne_zero
    apply this; rw [hs0, h0]; ring
  have hp_s : ¬ (p : ℤ) ∣ 2 * s := by
    intro hd
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hd with h | h
    · have : p ∣ 2 := by exact_mod_cast h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
      exact hp2 this
    · apply hy0
      rw [← hss]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd s p).2 h
  -- Hensel
  have hn1 : ‖((2 * s : ℤ) : ℤ_[p])‖ = 1 := by
    have h1 : ‖((2 * s : ℤ) : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ¬ ‖((2 * s : ℤ) : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact hp_s
    exact le_antisymm h1 (not_lt.1 h2)
  have hn2 : ‖((s ^ 2 - z : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).2 hdvd
  obtain ⟨w, hw, -⟩ := hensels_lemma (p := p) (R := ℤ) (F := (Polynomial.X ^ 2 - Polynomial.C z : Polynomial ℤ))
    (a := (s : ℤ_[p])) (by
      simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.derivative_sub,
        Polynomial.derivative_X_pow, Polynomial.derivative_C, Polynomial.aeval_mul]
      have e1 : (s : ℤ_[p]) ^ 2 - (algebraMap ℤ ℤ_[p]) z = ((s ^ 2 - z : ℤ) : ℤ_[p]) := by simp
      have e2 : (algebraMap ℤ ℤ_[p]) ((2 : ℕ) : ℤ) * (s : ℤ_[p]) ^ (2 - 1) -
          (Polynomial.aeval (s : ℤ_[p])) (0 : Polynomial ℤ) = ((2 * s : ℤ) : ℤ_[p]) := by simp
      rw [e1, e2, hn1]; simpa using hn2)
  simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C] at hw
  refine ⟨PadicInt.toZModPow r w, ?_⟩
  have h1 : w ^ 2 = (z : ℤ_[p]) := by
    have : w ^ 2 - (algebraMap ℤ ℤ_[p]) z = 0 := hw
    simpa [sub_eq_zero] using this
  have h2 := congrArg (PadicInt.toZModPow (p := p) r) h1
  rw [map_pow, map_intCast] at h2
  rw [hyz, ← h2]; ring
