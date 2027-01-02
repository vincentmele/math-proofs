import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3

/-!
# Stage 5c (1): small facts for Lemma 7.7 in its mission-B form

Jacobi symbols modulo 3 and 5, `a = sqf(a) b²`, and the admissible units (the converse direction of `residues_with_character`).
The definitions `sqfPart`, `IsAdmissible` are the Prove2Me mission's (bundle `Def_PomeranceWagstaffBases`).
-/

namespace PW5

open PomeranceWagstaffBases

lemma sqf_decomp {a : ℕ} (ha : 1 ≤ a) : ∃ b : ℕ, 0 < b ∧ a = sqfPart a * b ^ 2 :=
  PW.exists_sq_mul (by omega)

/-- `J(a | n) = J(s | n)` for `a = s b²` and `n` prime to `b`. -/
lemma jac_sqf {a b s n : ℕ} (hab : a = s * b ^ 2) (hbn : Nat.Coprime b n) :
    jacobiSym (a : ℤ) n = jacobiSym (s : ℤ) n := by
  have hg : Int.gcd (b : ℤ) (n : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hbn
  rw [hab]; push_cast
  rw [jacobiSym.mul_left, jacobiSym.sq_one' hg, mul_one]

lemma jac_mod5_pos {n : ℕ} (h : n % 5 = 1 ∨ n % 5 = 4) : jacobiSym (n : ℤ) 5 = 1 := by
  rw [jacobiSym.mod_left]
  rcases h with h | h
  · rw [show (n : ℤ) % ((5 : ℕ) : ℤ) = 1 by omega]; norm_num
  · rw [show (n : ℤ) % ((5 : ℕ) : ℤ) = 4 by omega]; norm_num

lemma jac_mod5_neg {n : ℕ} (h : n % 5 = 2 ∨ n % 5 = 3) : jacobiSym (n : ℤ) 5 = -1 := by
  rw [jacobiSym.mod_left]
  rcases h with h | h
  · rw [show (n : ℤ) % ((5 : ℕ) : ℤ) = 2 by omega]; norm_num
  · rw [show (n : ℤ) % ((5 : ℕ) : ℤ) = 3 by omega]; norm_num

/-- `J(5 | n) = J(n | 5)` for odd `n`. -/
lemma jac_five_left {n : ℕ} (hn : Odd n) : jacobiSym (5 : ℤ) n = jacobiSym (n : ℤ) 5 := by
  have := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := n) (by norm_num) hn
  simpa using this

/-- `J(3 | n) = 1` for `n ≡ 3 (mod 4)`, `n ≡ 2 (mod 3)`. -/
lemma jac_three_eq_one {n : ℕ} (h4 : n % 4 = 3) (h3 : n % 3 = 2) : jacobiSym (3 : ℤ) n = 1 := by
  have hrec := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := n) (by norm_num) h4
  have e3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
  rw [e3] at hrec
  rw [hrec, jacobiSym.mod_left, show ((n : ℤ) % ((3 : ℕ) : ℤ)) = 2 by omega]
  norm_num

/-- `J(3 | n) = -1` for `n ≡ 3 (mod 4)`, `n ≡ 1 (mod 3)`. -/
lemma jac_three_eq_neg_one {n : ℕ} (h4 : n % 4 = 3) (h3 : n % 3 = 1) : jacobiSym (3 : ℤ) n = -1 := by
  have hrec := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := n) (by norm_num) h4
  have e3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
  rw [e3] at hrec
  rw [hrec, jacobiSym.mod_left, show ((n : ℤ) % ((3 : ℕ) : ℤ)) = 1 by omega]
  norm_num

lemma adm_mod_prime {q u p : ℕ} (h : IsAdmissible q u) (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ∣ q) :
    u % p ≠ 0 ∧ u % p ≠ 1 := by
  obtain ⟨hc, -, hl⟩ := h
  refine ⟨fun h0 => ?_, fun h1 => hl p hp hp2 hpq (by rw [Nat.ModEq, h1, Nat.mod_eq_of_lt hp.one_lt])⟩
  have : p ∣ Nat.gcd u q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) hpq
  rw [hc] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma adm_mod3 {q u : ℕ} (h : IsAdmissible q u) (h3 : 3 ∣ q) : u % 3 = 2 := by
  have := adm_mod_prime h Nat.prime_three (by norm_num) h3
  omega

/-- The prime 5 and the units of `χ_a = 1`: if `sqf(a) ∈ {5, 15}`, `4a ∣ q`, an admissible `u` with `J(a | u) = 1` is `≡ 4 (mod 5)`. -/
lemma adm_mod5 {a q u : ℕ} (ha : 1 ≤ a) (hs : sqfPart a = 5 ∨ sqfPart a = 15) (hq : 4 * a ∣ q)
    (h : IsAdmissible q u) (hJ : jacobiSym (a : ℤ) u = 1) : u % 5 = 4 := by
  obtain ⟨b, hb0, hab⟩ := sqf_decomp ha
  generalize hsd : sqfPart a = s at hab hs
  have h5a : 5 ∣ a := by
    rw [hab]
    rcases hs with hs | hs <;> rw [hs]
    · exact Dvd.dvd.mul_right (dvd_refl 5) _
    · exact Dvd.dvd.mul_right (by norm_num) _
  have h5q : 5 ∣ q := (h5a.trans (Dvd.intro_left 4 rfl)).trans hq
  have hbq : b ∣ q := (show b ∣ 4 * a from ⟨4 * s * b, by rw [hab]; ring⟩).trans hq
  have hbu : Nat.Coprime b u := (Nat.Coprime.coprime_dvd_left hbq h.1.symm)
  have hu5 := adm_mod_prime h (by norm_num : Nat.Prime 5) (by norm_num) h5q
  have hu4 : u % 4 = 3 := h.2.1
  have huodd : Odd u := by rw [Nat.odd_iff]; omega
  rw [jac_sqf hab hbu] at hJ
  have key : jacobiSym (5 : ℤ) u = 1 := by
    rcases hs with hs | hs
    · rw [hs] at hJ; exact_mod_cast hJ
    · rw [hs] at hJ
      have h3q : 3 ∣ q := by
        have h3a : 3 ∣ a := by
          rw [hab, hs]; exact Dvd.dvd.mul_right (by norm_num) _
        exact (h3a.trans (Dvd.intro_left 4 rfl)).trans hq
      have hu3 := adm_mod3 h h3q
      have e15 : ((15 : ℕ) : ℤ) = 3 * 5 := by norm_num
      rw [e15, jacobiSym.mul_left, jac_three_eq_one hu4 hu3, one_mul] at hJ
      exact hJ
  rw [jac_five_left huodd] at key
  by_contra hne
  have : u % 5 = 2 ∨ u % 5 = 3 := by omega
  rw [jac_mod5_neg this] at key
  norm_num at key

lemma pow_parity {c m k : ℕ} (h : c ^ 2 ≡ 1 [MOD m]) :
    (Even k → c ^ k ≡ 1 [MOD m]) ∧ (Odd k → c ^ k ≡ c [MOD m]) := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [← two_mul, pow_mul]
    simpa using h.pow j
  · rintro ⟨j, rfl⟩
    rw [pow_succ, pow_mul]
    simpa using (h.pow j).mul_right c

lemma prod_modEq_pow {k m c : ℕ} (u : Fin k → ℕ) (h : ∀ i, u i ≡ c [MOD m]) :
    ∏ i, u i ≡ c ^ k [MOD m] := by
  have h1 : ∀ i, ((u i : ℕ) : ZMod m) = (c : ZMod m) :=
    fun i => (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h i)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [Finset.prod_congr rfl (fun i _ => h1 i)]
  simp

/-- **The converse part of Lemma 7.7** (the paper, `lem:residuesstar`, last sentence). -/
theorem residues_converse {a q α : ℕ} (ha : 1 ≤ a) (hq : 4 * a ∣ q)
    (hnot : ¬ ((3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) ∧
      (sqfPart a = 5 ∨ sqfPart a = 15 → (α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]))))
    (k : ℕ) (u : Fin k → ℕ) (hu : ∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) :
    ¬ ∏ i, u i ≡ α [MOD q] := by
  intro hp
  apply hnot
  have h4q : 4 ∣ q := (Dvd.intro a rfl).trans hq
  have hp4 : ∏ i, u i ≡ α [MOD 4] := hp.of_dvd h4q
  have hu4 : ∏ i, u i ≡ 3 ^ k [MOD 4] := prod_modEq_pow u (fun i => (hu i).1.2.1)
  have hα4 : α ≡ 3 ^ k [MOD 4] := hp4.symm.trans hu4
  have hpar4 := pow_parity (c := 3) (m := 4) (k := k) (by decide)
  refine ⟨fun h3 => ?_, fun hs => ?_⟩
  · have h3' : 3 ∣ q := h3
    have hp3 : ∏ i, u i ≡ α [MOD 3] := hp.of_dvd h3'
    have hu3 : ∏ i, u i ≡ 2 ^ k [MOD 3] :=
      prod_modEq_pow u (fun i => by have := adm_mod3 (hu i).1 h3'; unfold Nat.ModEq; omega)
    have hα3 : α ≡ 2 ^ k [MOD 3] := hp3.symm.trans hu3
    have hpar3 := pow_parity (c := 2) (m := 3) (k := k) (by decide)
    rcases Nat.even_or_odd k with he | ho
    · have e3 := hα3.trans (hpar3.1 he)
      have e4 := hα4.trans (hpar4.1 he)
      unfold Nat.ModEq at e3 e4 ⊢
      omega
    · have e3 := hα3.trans (hpar3.2 ho)
      have e4 := hα4.trans (hpar4.2 ho)
      unfold Nat.ModEq at e3 e4 ⊢
      omega
  · have h5q : 5 ∣ q := by
      obtain ⟨b, hb0, hab⟩ := sqf_decomp ha
      have h5a : 5 ∣ a := by
        rw [hab]
        rcases hs with hs | hs <;> rw [hs]
        · exact Dvd.dvd.mul_right (dvd_refl 5) _
        · exact Dvd.dvd.mul_right (by norm_num) _
      exact (h5a.trans (Dvd.intro_left 4 rfl)).trans hq
    have hp5 : ∏ i, u i ≡ α [MOD 5] := hp.of_dvd h5q
    have hu5 : ∏ i, u i ≡ 4 ^ k [MOD 5] :=
      prod_modEq_pow u (fun i => by have := adm_mod5 ha hs hq (hu i).1 (hu i).2; unfold Nat.ModEq; omega)
    have hα5 : α ≡ 4 ^ k [MOD 5] := hp5.symm.trans hu5
    have hpar5 := pow_parity (c := 4) (m := 5) (k := k) (by decide)
    rcases Nat.even_or_odd k with he | ho
    · have e5 := hα5.trans (hpar5.1 he)
      have e4 := hα4.trans (hpar4.1 he)
      unfold Nat.ModEq at e5 e4 ⊢
      omega
    · have e5 := hα5.trans (hpar5.2 ho)
      have e4 := hα4.trans (hpar4.2 ho)
      unfold Nat.ModEq at e5 e4 ⊢
      omega

end PW5
