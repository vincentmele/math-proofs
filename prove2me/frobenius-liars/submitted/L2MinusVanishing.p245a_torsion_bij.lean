import Mathlib
import Definitions.Def_L2MinusVanishing

theorem solution {S k : Type*} [CommRing S] [CommRing k] (π : S →+* k)
    (hsurj : Function.Surjective π) (p r m : ℕ) (hp : p.Prime) (hr : 1 ≤ r)
    (hpS : (p : S) ^ r = 0) (hker : ∀ s, π s = 0 → (p : S) ∣ s) (hm : 0 < m) (hcop : Nat.Coprime m p) :
    Set.BijOn π {x : S | x ^ m = 1} {z : k | z ^ m = 1} := by
  have hK : ∀ w : S, π w = 1 → w ^ (p ^ (r - 1)) = 1 := by
    intro w hw
    have hd : (p : S) ∣ w - 1 := hker _ (by rw [map_sub, hw, map_one, sub_self])
    have := dvd_sub_pow_of_dvd_sub hd (r - 1)
    rw [Nat.sub_add_cancel hr, hpS, one_pow, zero_dvd_iff, sub_eq_zero] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [← map_pow, hx, map_one]
  · intro x hx y hy hxy
    simp only [Set.mem_setOf_eq] at hx hy
    have hym : y ^ (m - 1) * y = 1 := by rw [← pow_succ, Nat.sub_add_cancel hm, hy]
    set w := x * y ^ (m - 1) with hw
    have hwm : w ^ m = 1 := by
      rw [hw, mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
    have hπw : π w = 1 := by
      have : π w = π (y ^ m) := by
        rw [hw, map_mul, hxy, ← map_mul, ← pow_succ', Nat.sub_add_cancel hm]
      rw [this, hy, map_one]
    have hwp := hK w hπw
    have hg := pow_gcd_eq_one.2 ⟨hwm, hwp⟩
    rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right (r - 1) hcop), pow_one] at hg
    calc x = x * (y ^ (m - 1) * y) := by rw [hym, mul_one]
      _ = w * y := by rw [hw]; ring
      _ = y := by rw [hg, one_mul]
  · intro z hz
    simp only [Set.mem_setOf_eq] at hz
    obtain ⟨x0, rfl⟩ := hsurj z
    have h1 : (x0 ^ m) ^ (p ^ (r - 1)) = 1 := hK _ (by rw [map_pow]; exact hz)
    have hφ : 1 ≤ Nat.totient m := Nat.totient_pos.2 hm
    have hE : p ^ ((r - 1) * Nat.totient m) = p ^ (r - 1) * p ^ ((r - 1) * (Nat.totient m - 1)) := by
      rw [← pow_add]; congr 1
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hφ
      rw [ht]; simp [Nat.mul_add]
    refine ⟨x0 ^ (p ^ ((r - 1) * Nat.totient m)), ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]
      rw [← pow_mul, hE]
      have : p ^ (r - 1) * p ^ ((r - 1) * (Nat.totient m - 1)) * m =
          m * p ^ (r - 1) * p ^ ((r - 1) * (Nat.totient m - 1)) := by ring
      rw [this, pow_mul, pow_mul, h1, one_pow]
    · simp only [map_pow]
      have h2 : p ^ ((r - 1) * Nat.totient m) % m = 1 % m := by
        have : (p ^ Nat.totient m) ^ (r - 1) ≡ 1 ^ (r - 1) [MOD m] :=
          Nat.ModEq.pow _ (Nat.ModEq.pow_totient hcop.symm)
        rw [← pow_mul, mul_comm, one_pow] at this
        exact this
      rw [pow_eq_pow_mod _ hz, h2, ← pow_eq_pow_mod _ hz, pow_one]
