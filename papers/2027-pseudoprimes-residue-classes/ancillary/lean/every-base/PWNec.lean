import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1

/-!
# Stage 5d (12): `necessity` in the form of the Prove2Me mission (PW's Lemma 4.1, all three conditions)

(i) and (ii) for every class containing a pseudoprime: `PW2a.necessity` (stage 3).  (iii): for `g` even the pseudoprime `n` is itself the witness `k`:
`n` is even, so `n - 1` is odd, so `ℓ_a(p)` is odd for every prime `p ∣ n` with `p ∤ 2a`, so `J(a | p) = 1`, and `J(a | n_{2a}) = 1` by multiplicativity.
-/

namespace PW5

/-- `J(a | d) = 1` for every divisor `d` of the even pseudoprime `n` that is prime to `2a`. -/
theorem jac_divisor_one {a n : ℕ} (ha : 2 ≤ a) (hn : PW2a.IsPseudoprime a n) (hev : Even n) :
    ∀ d : ℕ, d ∣ n → Nat.Coprime d (2 * a) → jacobiSym (a : ℤ) d = 1 := by
  obtain ⟨hn1, -, hpow⟩ := hn
  have hn1' : 1 ≤ n := hn1.le
  have hnodd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩
  intro d
  induction d using Nat.recOnMul with
  | zero => intro h; exfalso; have := Nat.eq_zero_of_zero_dvd h; omega
  | one => intro _ _; simp
  | prime p hp =>
    intro hpn hcop
    have hpa : ¬ p ∣ a := by
      intro h
      have h2 : p ∣ 2 * a := h.mul_left 2
      have := Nat.dvd_gcd (dvd_refl p) h2
      rw [hcop] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have hc : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
    have h1 : PW2a.ell a p ∣ n - 1 := PW.ell_dvd_pred hpow hpn hc hn1'
    exact PW.jac_prime_of_odd_order hp hpa (Odd.of_dvd_nat hnodd h1)
  | mul x y hx hy =>
    intro hxy hcop
    have hx0 : x ≠ 0 := by rintro rfl; simp at hxy; omega
    have hy0 : y ≠ 0 := by rintro rfl; simp at hxy; omega
    have e1 := hx (Dvd.dvd.trans (Dvd.intro _ rfl) hxy) (Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) hcop)
    have e2 := hy (Dvd.dvd.trans (Dvd.intro_left _ rfl) hxy) (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hcop)
    rw [jacobiSym.mul_right' _ hx0 hy0, e1, e2]; norm_num

end PW5
