import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWChebMain

/-!
# Stage 5d (1): auxiliary primes from the Chebotarev route (`power_residue_primes`, stage 5b, unconditional)

Lemma 7.9 of the paper in the generator form: for `a ≥ 2`, an odd prime `ℓ`, `ℓ ∣ W`, a unit `c` modulo `W` with `c ≡ 1 (mod ℓ)`, there are
infinitely many primes `p ≡ c^j (mod W)`, `j` prime to the order of `c`, such that `a` is an `ℓ`-th power modulo `p`.
Here: for `M ∣ W`, `p ≡ 1 (mod M)` if and only if `c ≡ 1 (mod M)` (`mod_one_iff_of_gen`), and the consequences used in
Step 1 of the proofs of Theorems 8.2 and 9.1 of the paper.
-/

namespace PW5

theorem mod_one_iff_of_gen {W M c j p : ℕ} (hMW : M ∣ W) (hj : Nat.Coprime j (orderOf (c : ZMod W)))
    (hp : p ≡ c ^ j [MOD W]) : p ≡ 1 [MOD M] ↔ c ≡ 1 [MOD M] := by
  have hpM : p ≡ c ^ j [MOD M] := hp.of_dvd hMW
  constructor
  · intro h1
    have h2 : c ^ j ≡ 1 [MOD M] := hpM.symm.trans h1
    have h3 : (c : ZMod M) ^ j = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
      simpa using this
    have h4 : orderOf (c : ZMod M) ∣ j := orderOf_dvd_of_pow_eq_one h3
    have h5 : orderOf (c : ZMod M) ∣ orderOf (c : ZMod W) := by
      have := orderOf_map_dvd (ZMod.castHom hMW (ZMod M)).toMonoidHom (c : ZMod W)
      simpa using this
    have h6 : orderOf (c : ZMod M) = 1 :=
      Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h4 hj) h5
    have h7 : (c : ZMod M) = 1 := orderOf_eq_one_iff.mp h6
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h7)
  · intro h1
    refine hpM.trans ?_
    simpa using h1.pow j

theorem aux_prime {a ℓ W c : ℕ} (ha : 2 ≤ a) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hW : 0 < W) (hℓW : ℓ ∣ W)
    (hc : Nat.Coprime c W) (hc1 : c ≡ 1 [MOD ℓ]) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ (∃ j : ℕ, p ≡ c ^ j [MOD W]) ∧
      (∀ M : ℕ, M ∣ W → (p ≡ 1 [MOD M] ↔ c ≡ 1 [MOD M])) ∧ ∃ x : ZMod p, x ^ ℓ = (a : ZMod p) := by
  have hinf := PomeranceWagstaffBases.power_residue_primes a ℓ W c ha hℓ hℓ2 hW hℓW hc hc1
  obtain ⟨p, ⟨hp, ⟨j, hj, hpj⟩, hx⟩, hNp⟩ := hinf.exists_gt N
  exact ⟨p, hp, hNp, ⟨j, hpj⟩, fun M hM => mod_one_iff_of_gen hM hj hpj, hx⟩

/-- If `a` is an `ℓ`-th power modulo the prime `p ∤ a` and `ℓ ∣ p - 1`, then `a^((p-1)/ℓ) ≡ 1 (mod p)`. -/
theorem pow_of_lth_power {a ℓ p : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (hℓp : ℓ ∣ p - 1)
    (hx : ∃ x : ZMod p, x ^ ℓ = (a : ZMod p)) : a ^ ((p - 1) / ℓ) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := hx
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpa
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hℓ0 : ℓ ≠ 0 := by rintro rfl; simp at hℓp; have := hp.two_le; omega
    rw [zero_pow hℓ0] at hx
    exact ha0 hx.symm
  have h1 : (a : ZMod p) ^ ((p - 1) / ℓ) = 1 := by
    rw [← hx, ← pow_mul, Nat.mul_div_cancel' hℓp]
    exact ZMod.pow_card_sub_one_eq_one hx0
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h1)

end PW5
