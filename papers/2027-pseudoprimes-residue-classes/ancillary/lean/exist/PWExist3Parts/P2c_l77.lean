import Mathlib
import PWExistStatement
import PWExist2b78
import PWExist2a
import P1_chi
import P2a_adm
import P2b_flip

namespace PW2a

/-! ### Lemma 7.7 of the paper (`lem:residuesstar`) for the covered bases -/

/-- The shape of `a` that Lemma 7.7 is proved for here (the review of the notes on existence, item 4): `a` is a square, or `3 c²`, or some prime `p ≠ 3, 5`
divides `sqf(a)` (`v_p(a)` odd).  (`a ∈ {5 c², 15 c²}` is the case of the paper's condition (R2) and is not covered.) -/
def AStruct (a : ℕ) : Prop :=
  (∃ c, a = c ^ 2) ∨ (∃ c, a = 3 * c ^ 2) ∨ (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ≠ 5 ∧ Odd (a.factorization p))

/-- Two admissible units with `χ_a = -1` are replaced by two with `χ_a = 1` and the same product. -/
lemma flip_pair {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q)
    (hA : ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ p ≠ 5 ∧ Odd (a.factorization p))
    {x y : ℤ} (hx : Adm q x) (hy : Adm q y)
    (hχx : chiA a q hq hq0 (x : ZMod q) = -1) (hχy : chiA a q hq hq0 (y : ZMod q) = -1) :
    ∃ x' y' : ℤ, Adm q x' ∧ Adm q y' ∧ chiA a q hq hq0 (x' : ZMod q) = 1 ∧
      chiA a q hq hq0 (y' : ZMod q) = 1 ∧ x' * y' ≡ x * y [ZMOD q] := by
  obtain ⟨hx1, hx4, hx3⟩ := hx
  obtain ⟨hy1, hy4, hy3⟩ := hy
  obtain ⟨p, hp, hp3, hp5, hpodd⟩ := hA
  obtain ⟨c, hc⟩ : ∃ c, FlipOK a q x y c := by
    by_cases hp2 : p = 2
    · subst hp2
      exact exists_flip_two hq hq0 hpodd hx3 hy3
    · exact exists_flip_odd hq hq0 hp (seven_le_of_prime hp hp2 hp3 hp5) hpodd hx1 hx3 hy3
  obtain ⟨hcq, hc4, hcJ, hcl⟩ := hc
  obtain ⟨c', hcc'⟩ := exists_inv hcq
  have h4q : 4 ∣ q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
  have hc4z : (c : ℤ) ≡ 1 [ZMOD 4] := by unfold Int.ModEq; omega
  have hcc'z : (c : ℤ) * c' ≡ 1 [ZMOD q] := by
    have := Int.natCast_modEq_iff.mpr hcc'
    simpa using this
  have hcq' : Nat.Coprime c' q := (coprime_of_mul_modEq_one hcc').2
  have hc'4 : (c' : ℤ) ≡ 1 [ZMOD 4] := by
    have h1 : (c : ℤ) * c' ≡ 1 [ZMOD 4] := hcc'z.of_dvd (by exact_mod_cast h4q)
    have h2 : (c : ℤ) * c' ≡ 1 * c' [ZMOD 4] := hc4z.mul_right c'
    rw [one_mul] at h2
    exact h2.symm.trans h1
  have hcz : IsCoprime (c : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcq
  have hc'z : IsCoprime (c' : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcq'
  have hxz : IsCoprime x (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hx1
  have hyz : IsCoprime y (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hy1
  -- χ on c and c'
  have hχc : chiA a q hq hq0 (c : ZMod q) = -1 := by
    rw [chiA_apply_nat hq hq0 hcq, hcJ]; simp
  have hcc'zm : (c : ZMod q) * (c' : ZMod q) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcc'
    simpa using this
  have hχc' : chiA a q hq hq0 (c' : ZMod q) = -1 := by
    have h1 : chiA a q hq hq0 (c : ZMod q) * chiA a q hq hq0 (c' : ZMod q) = 1 := by
      rw [← map_mul, hcc'zm, map_one]
    rw [hχc] at h1
    linear_combination -h1
  refine ⟨x * c, y * c', ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Int.isCoprime_iff_gcd_eq_one.mp (hxz.mul_left hcz)
  · have := hx4.mul hc4z
    simpa using this
  · intro ℓ hℓ hℓ2 hℓq h
    exact (hcl ℓ hℓ hℓ2 hℓq).1 (by simpa [mul_comm] using h)
  · exact Int.isCoprime_iff_gcd_eq_one.mp (hyz.mul_left hc'z)
  · have := hy4.mul hc'4
    simpa using this
  · intro ℓ hℓ hℓ2 hℓq h
    apply (hcl ℓ hℓ hℓ2 hℓq).2
    have hℓz : (ℓ : ℤ) ∣ (q : ℤ) := by exact_mod_cast hℓq
    have h1 : y * c' * c ≡ 1 * c [ZMOD ℓ] := h.mul_right c
    have h2 : y * c' * c = y * (c * c') := by ring
    have h3 : (c : ℤ) * c' ≡ 1 [ZMOD ℓ] := hcc'z.of_dvd hℓz
    have h4 : y * (c * c') ≡ y * 1 [ZMOD ℓ] := h3.mul_left y
    rw [h2, one_mul] at h1
    rw [mul_one] at h4
    exact (h4.symm.trans h1).symm
  · push_cast
    rw [map_mul, hχx, hχc]; norm_num
  · push_cast
    rw [map_mul, hχy, hχc']; norm_num
  · have h1 : x * c * (y * c') = x * y * (c * c') := by ring
    rw [h1]
    have h2 : x * y * (c * c') ≡ x * y * 1 [ZMOD q] := hcc'z.mul_left (x * y)
    rw [mul_one] at h2
    exact h2

lemma lemma77_rep {q : ℕ} (hq : 4 ∣ q) (hq0 : 0 < q) {α : ℤ} (hα : Int.gcd α q = 1)
    (hR1 : 3 ∣ q → (α ≡ 1 [ZMOD 3] ↔ α ≡ 1 [ZMOD 4])) :
    ∃ n : ℤ, n ≡ α [ZMOD q] ∧ (n ≡ 1 [ZMOD 12] ∨ n ≡ 11 [ZMOD 12]) := by
  have hcop : ∀ p : ℕ, p.Prime → p ∣ q → ¬ ((p : ℤ) ∣ α) := by
    intro p hp hpq hpa
    have h1 : (p : ℤ) ∣ (Int.gcd α q : ℤ) := Int.dvd_coe_gcd hpa (by exact_mod_cast hpq)
    rw [hα] at h1
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hα2 : α % 2 = 1 := by
    have := hcop 2 Nat.prime_two (dvd_trans (by norm_num) hq)
    omega
  by_cases h3 : 3 ∣ q
  · have hα3 : α % 3 ≠ 0 := by
      have := hcop 3 Nat.prime_three h3
      omega
    refine ⟨α, Int.ModEq.refl _, ?_⟩
    have hr := hR1 h3
    unfold Int.ModEq at hr ⊢
    omega
  · have hco : Nat.Coprime q 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; exact h3
    have h4 : (α ≡ 1 [ZMOD 4]) ∨ (α ≡ 3 [ZMOD 4]) := by
      unfold Int.ModEq; omega
    rcases h4 with h4 | h4
    · obtain ⟨n, hn1, hn2⟩ := int_crt hco α 1
      refine ⟨n, hn1, Or.inl ?_⟩
      have hn4 : n ≡ α [ZMOD 4] := hn1.of_dvd (by exact_mod_cast hq)
      unfold Int.ModEq at hn4 hn2 h4 ⊢
      omega
    · obtain ⟨n, hn1, hn2⟩ := int_crt hco α 2
      refine ⟨n, hn1, Or.inr ?_⟩
      have hn4 : n ≡ α [ZMOD 4] := hn1.of_dvd (by exact_mod_cast hq)
      unfold Int.ModEq at hn4 hn2 h4 ⊢
      omega

/-- **Lemma 7.7 of the paper** (`lem:residuesstar`), for the bases of shape `AStruct a` (so (R2) is void), from Lemma 7.7 with `a = 1`
(`h94`, paper 242's `lemma_9_4_residues`): a unit `α` modulo `q` (`4a ∣ q`) with `χ_a(α) = 1` satisfying (R1) is a product of `k ∈ {2, 3}`
admissible units with `χ_a = 1`. -/
theorem lemma77 (h94 : Res94) {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (hA : AStruct a) {α : ℤ}
    (hα : Int.gcd α q = 1) (hχ : chiA a q hq hq0 (α : ZMod q) = 1)
    (hR1 : 3 ∣ q → (α ≡ 1 [ZMOD 3] ↔ α ≡ 1 [ZMOD 4])) :
    PW.RStarChi q (chiA a q hq hq0) α := by
  have h4q : 4 ∣ q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
  obtain ⟨k, hk, as, has, hprod⟩ := h94 q hq0 α hα (lemma77_rep h4q hq0 hα hR1)
  have hadm : ∀ i, Adm q (as i) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := has i
    refine ⟨?_, h2, ?_⟩
    · rwa [lcm_four h4q] at h1
    · intro ℓ hℓ hℓ2 hℓq hcon
      apply h3 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓq, hq0.ne'⟩) hℓ2
      have := (Int.modEq_iff_dvd).mp hcon.symm
      simpa using this
  have hunit : ∀ i, IsUnit ((as i : ℤ) : ZMod q) := by
    intro i
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (hadm i).1
    have : (u : ZMod q) * ((as i : ℤ) : ZMod q) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod q)) huv
      simpa using this
    exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact this)
  have hsign : ∀ i, chiA a q hq hq0 ((as i : ℤ) : ZMod q) = 1 ∨
      chiA a q hq hq0 ((as i : ℤ) : ZMod q) = -1 := fun i => chiA_eq_one_or_neg hq hq0 (hunit i)
  have hprodχ : ∏ i, chiA a q hq hq0 ((as i : ℤ) : ZMod q) = 1 := by
    rw [← map_prod]
    have : ((∏ i, as i : ℤ) : ZMod q) = (α : ZMod q) := by
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hprod
    rw [← hχ]
    congr 1
    rw [← this]; push_cast; rfl
  -- assemble an `RStarChi` from a family with all `χ_a = 1`
  have finish : ∀ (u : Fin k → ℤ), (∀ i, Adm q (u i)) →
      (∀ i, chiA a q hq hq0 ((u i : ℤ) : ZMod q) = 1) → ∏ i, u i ≡ α [ZMOD q] →
      PW.RStarChi q (chiA a q hq hq0) α := by
    intro u hu hχu hp
    exact ⟨k, u, by omega, fun i => ⟨(hu i).1, (hu i).2.1, (hu i).2.2, hχu i⟩, hp⟩
  have finish2 : ∀ x y : ℤ, Adm q x → Adm q y → chiA a q hq hq0 (x : ZMod q) = 1 →
      chiA a q hq hq0 (y : ZMod q) = 1 → x * y ≡ α [ZMOD q] → PW.RStarChi q (chiA a q hq hq0) α := by
    intro x y hx hy hχx hχy hp
    refine ⟨2, ![x, y], le_refl _, fun i => ?_, by simpa [Fin.prod_univ_two] using hp⟩
    fin_cases i
    · exact ⟨hx.1, hx.2.1, hx.2.2, hχx⟩
    · exact ⟨hy.1, hy.2.1, hy.2.2, hχy⟩
  have finish3 : ∀ x y z : ℤ, Adm q x → Adm q y → Adm q z → chiA a q hq hq0 (x : ZMod q) = 1 →
      chiA a q hq hq0 (y : ZMod q) = 1 → chiA a q hq hq0 (z : ZMod q) = 1 → x * y * z ≡ α [ZMOD q] →
      PW.RStarChi q (chiA a q hq hq0) α := by
    intro x y z hx hy hz hχx hχy hχz hp
    refine ⟨3, ![x, y, z], by norm_num, fun i => ?_, by simpa [Fin.prod_univ_three] using hp⟩
    fin_cases i
    · exact ⟨hx.1, hx.2.1, hx.2.2, hχx⟩
    · exact ⟨hy.1, hy.2.1, hy.2.2, hχy⟩
    · exact ⟨hz.1, hz.2.1, hz.2.2, hχz⟩
  rcases hA with ⟨c, hc⟩ | ⟨c, hc⟩ | hp
  · exact finish as hadm (fun i => chi_one_of_sq hq hq0 hc (hadm i).1) hprod
  · exact finish as hadm (fun i => chi_one_of_three hq hq0 hc (hadm i)) hprod
  · -- a free prime: flip the negative signs in pairs
    rcases hk with rfl | rfl
    · rw [Fin.prod_univ_two] at hprodχ hprod
      have h0 := hsign 0
      have h1 := hsign 1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact finish2 _ _ (hadm 0) (hadm 1) h0 h1 hprod
      · rw [h0, h1] at hprodχ; norm_num at hprodχ
      · rw [h0, h1] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 1) h0 h1
        exact finish2 x' y' hx' hy' hχx' hχy' (hxy.trans hprod)
    · rw [Fin.prod_univ_three] at hprodχ hprod
      have h0 := hsign 0
      have h1 := hsign 1
      have h2 := hsign 2
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact finish3 _ _ _ (hadm 0) (hadm 1) (hadm 2) h0 h1 h2 hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 1) (hadm 2) h1 h2
        refine finish3 (as 0) x' y' (hadm 0) hx' hy' h0 hχx' hχy' ?_
        calc as 0 * x' * y' = as 0 * (x' * y') := by ring
          _ ≡ as 0 * (as 1 * as 2) [ZMOD q] := hxy.mul_left _
          _ = as 0 * as 1 * as 2 := by ring
          _ ≡ α [ZMOD q] := hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 2) h0 h2
        refine finish3 x' (as 1) y' hx' (hadm 1) hy' hχx' h1 hχy' ?_
        calc x' * as 1 * y' = as 1 * (x' * y') := by ring
          _ ≡ as 1 * (as 0 * as 2) [ZMOD q] := hxy.mul_left _
          _ = as 0 * as 1 * as 2 := by ring
          _ ≡ α [ZMOD q] := hprod
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 1) h0 h1
        refine finish3 x' y' (as 2) hx' hy' (hadm 2) hχx' hχy' h2 ?_
        calc x' * y' * as 2 ≡ as 0 * as 1 * as 2 [ZMOD q] := hxy.mul_right _
          _ ≡ α [ZMOD q] := hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ

end PW2a
