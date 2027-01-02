import Mathlib

namespace PW2a

/-! ### The character `χ_a` modulo `q` (the paper, Lemma 2.2) and Jacobi-symbol facts -/

/-- The Jacobi symbol `J(a | n)` depends only on `n` modulo `4a`, for odd `n`. -/
lemma jac_congr {a x y : ℕ} (hx : Odd x) (hy : Odd y) (h : x ≡ y [MOD 4 * a]) :
    jacobiSym (a : ℤ) x = jacobiSym (a : ℤ) y := by
  have h1 := jacobiSym.mod_right' a hx
  have h2 := jacobiSym.mod_right' a hy
  rw [h1, h2]
  have : x % (4 * a) = y % (4 * a) := h
  rw [this]

lemma odd_mod_of_even_dvd {q n : ℕ} (hq : 2 ∣ q) (hn : Odd n) : Odd (n % q) := by
  rw [Nat.odd_iff] at hn ⊢
  have : (n % q) % 2 = n % 2 := Nat.mod_mod_of_dvd n hq
  omega

/-- `J(a | n) = J(a | n % q)` for odd `n` and `4a ∣ q`. -/
lemma jac_mod_q {a q n : ℕ} (hq : 4 * a ∣ q) (hn : Odd n) :
    jacobiSym (a : ℤ) n = jacobiSym (a : ℤ) (n % q) := by
  have h2q : 2 ∣ q := (show 2 ∣ 4 * a from ⟨2 * a, by ring⟩).trans hq
  apply jac_congr hn (odd_mod_of_even_dvd h2q hn)
  have : n % q ≡ n [MOD q] := Nat.mod_modEq n q
  exact (this.of_dvd hq).symm

lemma unit_val_coprime {q : ℕ} [NeZero q] {x : ZMod q} (hx : IsUnit x) : Nat.Coprime x.val q := by
  obtain ⟨u, rfl⟩ := hx
  exact ZMod.val_coe_unit_coprime u

lemma unit_val_odd {q : ℕ} (hq : 2 ∣ q) (hq0 : 0 < q) {x : ZMod q} (hx : IsUnit x) : Odd x.val := by
  haveI : NeZero q := ⟨hq0.ne'⟩
  exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right hq (unit_val_coprime hx))

lemma unit_val_ne_zero {q : ℕ} (hq1 : 1 < q) {x : ZMod q} (hx : IsUnit x) : x.val ≠ 0 := by
  haveI : NeZero q := ⟨by omega⟩
  intro h
  have hc := unit_val_coprime hx
  rw [h] at hc
  have : q = 1 := by simpa using hc
  omega

lemma four_dvd_pos {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) : 0 < a ∧ 4 ≤ q ∧ 2 ∣ q := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
  refine ⟨ha, ?_, (show 2 ∣ 4 * a from ⟨2 * a, by ring⟩).trans hq⟩
  have := Nat.le_of_dvd hq0 hq
  omega

/-- The real character `χ_a` modulo `q` (for `4a ∣ q`, `q > 0`), as a Dirichlet character with values in `ℂ`:
on a unit `x` of `ZMod q` it is the Jacobi symbol `J(a | x.val)`; it is `0` on the non-units. -/
noncomputable def chiA (a q : ℕ) (hq : 4 * a ∣ q) (hq0 : 0 < q) : DirichletCharacter ℂ q where
  toFun := by classical exact fun x => if IsUnit x then ((jacobiSym (a : ℤ) x.val : ℤ) : ℂ) else 0
  map_one' := by
    classical
    haveI : Fact (1 < q) := ⟨by have := (four_dvd_pos hq hq0).2.1; omega⟩
    simp [ZMod.val_one, jacobiSym.one_right]
  map_mul' := by
    classical
    intro x y
    haveI : NeZero q := ⟨hq0.ne'⟩
    obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · have hxy : IsUnit (x * y) := hx.mul hy
        simp only [hx, hy, hxy, if_true]
        rw [ZMod.val_mul]
        have hxo := unit_val_odd h2 hq0 hx
        have hyo := unit_val_odd h2 hq0 hy
        have hx0 := unit_val_ne_zero (by omega) hx
        have hy0 := unit_val_ne_zero (by omega) hy
        rw [← jac_mod_q hq (hxo.mul hyo), jacobiSym.mul_right' _ hx0 hy0]
        push_cast
        ring
      · have : ¬ IsUnit (x * y) := fun h => hy ((IsUnit.mul_iff.mp h).2)
        simp [hx, hy, this]
    · have : ¬ IsUnit (x * y) := fun h => hx ((IsUnit.mul_iff.mp h).1)
      simp [hx, this]
  map_nonunit' := by
    classical
    intro x hx
    simp [hx]

open Classical in
lemma chiA_def {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (x : ZMod q) :
    chiA a q hq hq0 x = if IsUnit x then ((jacobiSym (a : ℤ) x.val : ℤ) : ℂ) else 0 := rfl

/-- The value of `χ_a` at a natural number prime to `q` is the Jacobi symbol. -/
lemma chiA_apply_nat {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {n : ℕ} (hn : Nat.Coprime n q) :
    chiA a q hq hq0 (n : ZMod q) = ((jacobiSym (a : ℤ) n : ℤ) : ℂ) := by
  haveI : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
  have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have hno : Odd n := Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right h2 hn)
  rw [chiA_def, if_pos hu, ZMod.val_natCast, ← jac_mod_q hq hno]

/-- `χ_a` is real: `χ_a ^ 2 = 1`. -/
lemma chiA_sq {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) : (chiA a q hq hq0) ^ 2 = 1 := by
  haveI : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨ha, h4, h2⟩ := four_dvd_pos hq hq0
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  have hu : IsUnit (u : ZMod q) := u.isUnit
  rw [chiA_def, if_pos hu]
  have hcop : Nat.Coprime (u : ZMod q).val q := ZMod.val_coe_unit_coprime u
  have hg : Int.gcd (a : ℤ) ((u : ZMod q).val) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.Coprime.coprime_dvd_left (Dvd.dvd.trans (show a ∣ 4 * a from ⟨4, by ring⟩) hq) hcop.symm
  have h1 := jacobiSym.sq_one hg
  exact_mod_cast h1

/-- `χ_a` takes the values `1` and `-1` only on units. -/
lemma chiA_eq_one_or_neg {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) {x : ZMod q} (hx : IsUnit x) :
    chiA a q hq hq0 x = 1 ∨ chiA a q hq hq0 x = -1 := by
  have h := congrArg (fun χ : DirichletCharacter ℂ q => χ x) (chiA_sq hq hq0)
  have h2 : chiA a q hq hq0 x ^ 2 = 1 := by
    obtain ⟨u, rfl⟩ := hx
    have := MulChar.pow_apply_coe (chiA a q hq hq0) 2 u
    rw [← this]
    simpa using h
  have h3 : chiA a q hq hq0 x * chiA a q hq hq0 x = 1 := by rw [← sq]; exact h2
  exact mul_self_eq_one_iff.mp h3

/-! ### Euler's criterion and the class `-1` -/

lemma jac_four_a_sub_one {a : ℕ} (ha : 0 < a) : jacobiSym (a : ℤ) (4 * a - 1) = 1 := by
  have hodd : Odd (4 * a - 1) := ⟨2 * a - 1, by omega⟩
  have hb : 1 < 4 * a - 1 := by omega
  have h1 : jacobiSym ((4 * a : ℕ) : ℤ) (4 * a - 1) = 1 := by
    rw [jacobiSym.mod_left]
    have h : ((4 * a : ℕ) : ℤ) % ((4 * a - 1 : ℕ) : ℤ) = 1 := by
      have e : ((4 * a : ℕ) : ℤ) = 1 + ((4 * a - 1 : ℕ) : ℤ) * 1 := by
        have : 1 ≤ 4 * a := by omega
        push_cast [Nat.cast_sub this]; ring
      rw [e, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hb)
    rw [h]; exact jacobiSym.one_left _
  have h2 : jacobiSym ((4 * a : ℕ) : ℤ) (4 * a - 1) =
      jacobiSym 4 (4 * a - 1) * jacobiSym (a : ℤ) (4 * a - 1) := by
    have : ((4 * a : ℕ) : ℤ) = 4 * (a : ℤ) := by push_cast; ring
    rw [this, jacobiSym.mul_left]
  rw [h2, jacobiSym.at_four hodd, one_mul] at h1
  exact h1

/-- `J(a | n) = 1` for odd `n` with `n ≡ -1 (mod 4a)`. -/
lemma jac_neg_class {a n : ℕ} (ha : 0 < a) (hn : Odd n) (h : 4 * a ∣ n + 1) :
    jacobiSym (a : ℤ) n = 1 := by
  rw [jacobiSym.mod_right' a hn]
  have hmod : n % (4 * a) = 4 * a - 1 := by
    obtain ⟨c, hc⟩ := h
    have hsm : n % (4 * a) = (4 * a - 1) % (4 * a) := by
      have h1 : (n + 1) % (4 * a) = 0 := by rw [hc]; exact Nat.mul_mod_right _ _
      have h2 : 1 ≤ 4 * a := by omega
      have h3 : n + 1 ≡ 0 [MOD 4 * a] := h1
      have h4 : n ≡ 4 * a - 1 [MOD 4 * a] := by
        have := h3.add_right (4 * a - 1)
        have e1 : n + 1 + (4 * a - 1) = n + 4 * a := by omega
        rw [e1] at this
        have e2 : (0 : ℕ) + (4 * a - 1) = 4 * a - 1 := by omega
        rw [e2] at this
        have : n + 4 * a ≡ n [MOD 4 * a] := by
          unfold Nat.ModEq; simp
        exact this.symm.trans ‹n + 4 * a ≡ 4 * a - 1 [MOD 4 * a]›
      exact h4
    rw [hsm]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  exact jac_four_a_sub_one ha

/-- Euler's criterion: `J(a | p) = 1` gives `a ^ (p / 2) ≡ 1 (mod p)`. -/
lemma pow_half_of_jac_one {a p : ℕ} (hp : p.Prime) (h : jacobiSym (a : ℤ) p = 1) :
    a ^ (p / 2) ≡ 1 [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 := legendreSym.eq_pow p (a : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym p (a : ℤ), h] at h1
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  simpa using h1.symm

end PW2a
