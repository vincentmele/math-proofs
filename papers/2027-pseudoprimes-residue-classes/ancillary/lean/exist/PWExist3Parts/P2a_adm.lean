import Mathlib
import P1_chi

namespace PW2a

/-! ### Admissible units, and `χ_a` on them (the paper, Lemma 7.7) -/

/-- A unit `u` modulo `q` is *admissible* (the paper, before Lemma 7.7): `u ≡ 3 (mod 4)` and `u ≢ 1` modulo every odd
prime of `q`. -/
def Adm (q : ℕ) (u : ℤ) : Prop :=
  Int.gcd u q = 1 ∧ u ≡ 3 [ZMOD 4] ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (u ≡ 1 [ZMOD ℓ])

/-- A natural representative, prime to `q`, of an integer prime to `q`. -/
lemma exists_natrep {q : ℕ} (hq0 : 0 < q) {x : ℤ} (hx : Int.gcd x q = 1) :
    ∃ n : ℕ, Nat.Coprime n q ∧ x ≡ (n : ℤ) [ZMOD q] := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hnn : (((x % q).toNat : ℕ) : ℤ) = x % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  refine ⟨(x % q).toNat, ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hx
    have h1 : (((x % q).toNat : ℕ) : ZMod q) = (x : ZMod q) := by
      rw [← ZMod.intCast_mod x q, ← hnn]
      simp
    have hu : IsUnit (x : ZMod q) := by
      have : (u : ZMod q) * (x : ZMod q) = 1 := by
        have := congrArg (fun z : ℤ => (z : ZMod q)) huv
        simpa using this
      exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact this)
    rw [← h1] at hu
    exact (ZMod.isUnit_iff_coprime _ _).mp hu
  · rw [hnn]
    exact (Int.mod_modEq x q).symm

lemma chiA_int_eq {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {x : ℤ} {n : ℕ}
    (hn : Nat.Coprime n q) (hxn : x ≡ (n : ℤ) [ZMOD q]) :
    chiA a q hq hq0 (x : ZMod q) = ((jacobiSym (a : ℤ) n : ℤ) : ℂ) := by
  have : (x : ZMod q) = (n : ZMod q) := by
    have := (ZMod.intCast_eq_intCast_iff x (n : ℤ) q).mpr hxn
    simpa using this
  rw [this]
  exact chiA_apply_nat hq hq0 hn

lemma three_dvd_of_a {a q : ℕ} (c : ℕ) (ha : a = 3 * c ^ 2) (hq : 4 * a ∣ q) : 3 ∣ q :=
  (show 3 ∣ 4 * a from ⟨4 * c ^ 2, by rw [ha]; ring⟩).trans hq

lemma jac_two_three_neg : jacobiSym (2 : ℤ) 3 = -1 := by
  have := jacobiSym.at_two (b := 3) (by decide)
  rw [this]
  decide

/-- If `a = c²`, every unit has `χ_a = 1`. -/
lemma chi_one_of_sq {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {c : ℕ} (hc : a = c ^ 2) {x : ℤ}
    (hx : Int.gcd x q = 1) : chiA a q hq hq0 (x : ZMod q) = 1 := by
  obtain ⟨n, hn, hxn⟩ := exists_natrep hq0 hx
  rw [chiA_int_eq hq hq0 hn hxn]
  have hcq : c ∣ q := (show c ∣ 4 * a from ⟨4 * c, by rw [hc]; ring⟩).trans hq
  have hcn : Nat.Coprime c n := (Nat.Coprime.coprime_dvd_left hcq hn.symm)
  have hg : Int.gcd (c : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcn
  have h1 := jacobiSym.sq_one' hg
  have : (a : ℤ) = (c : ℤ) ^ 2 := by rw [hc]; push_cast; ring
  rw [this, h1]
  simp

/-- If `a = 3 c²`, every admissible unit has `χ_a = 1` (here `3 ∣ q`, so the admissible units are `≡ 2 (mod 3)`). -/
lemma chi_one_of_three {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {c : ℕ} (hc : a = 3 * c ^ 2) {x : ℤ}
    (hx : Adm q x) : chiA a q hq hq0 (x : ZMod q) = 1 := by
  obtain ⟨hx1, hx4, hx3⟩ := hx
  have h3q : 3 ∣ q := three_dvd_of_a c hc hq
  obtain ⟨n, hn, hxn⟩ := exists_natrep hq0 hx1
  rw [chiA_int_eq hq hq0 hn hxn]
  have h4q : 4 ∣ q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
  have hn4 : (n : ℤ) ≡ 3 [ZMOD 4] := (hxn.of_dvd (by exact_mod_cast h4q)).symm.trans hx4
  have hn4' : n % 4 = 3 := by
    have := hn4; unfold Int.ModEq at this; omega
  have hn3 : n % 3 ≠ 0 := by
    intro h
    have : 3 ∣ n := Nat.dvd_of_mod_eq_zero h
    have h1 : 3 ∣ Nat.gcd n q := Nat.dvd_gcd this h3q
    rw [hn] at h1
    omega
  have hn3' : n % 3 ≠ 1 := by
    intro h
    apply hx3 3 Nat.prime_three (by norm_num) h3q
    have : (n : ℤ) ≡ 1 [ZMOD 3] := by unfold Int.ModEq; omega
    exact (hxn.of_dvd (by exact_mod_cast h3q)).trans this
  have hn32 : n % 3 = 2 := by omega
  have hcq : c ∣ q := (show c ∣ 4 * a from ⟨12 * c, by rw [hc]; ring⟩).trans hq
  have hcn : Nat.Coprime c n := (Nat.Coprime.coprime_dvd_left hcq hn.symm)
  have hg : Int.gcd (c : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcn
  have h1 := jacobiSym.sq_one' hg
  have ha : (a : ℤ) = 3 * (c : ℤ) ^ 2 := by rw [hc]; push_cast; ring
  rw [ha, jacobiSym.mul_left, h1, mul_one]
  have hnodd : Odd n := by rw [Nat.odd_iff]; omega
  have hrec := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := n) (by norm_num) hn4'
  have e3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
  rw [e3] at hrec
  rw [hrec, jacobiSym.mod_left, show ((n : ℤ) % ((3 : ℕ) : ℤ)) = 2 by omega, jac_two_three_neg]
  simp

end PW2a
