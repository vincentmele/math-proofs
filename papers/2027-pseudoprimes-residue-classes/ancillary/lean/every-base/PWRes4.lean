import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1
import PWRes2
import PWRes3

/-!
# Stage 5c (4): Lemma 7.7 for `sqf(a) ∈ {5, 15}`, and the assembly of `residues_with_character`
-/

namespace PW5

open PomeranceWagstaffBases

lemma jac_three_of_R1 {α : ℕ} (hodd : Odd α) (h3 : α % 3 ≠ 0) (hR : α % 3 = 1 ↔ α % 4 = 1) :
    jacobiSym (3 : ℤ) α = 1 := by
  have h4 : α % 4 = 1 ∨ α % 4 = 3 := by rw [Nat.odd_iff] at hodd; omega
  rcases h4 with h4 | h4
  · have h31 : α % 3 = 1 := hR.mpr h4
    have := jacobiSym.quadratic_reciprocity_one_mod_four (a := α) (b := 3) h4 (by decide)
    have e3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
    rw [e3] at this
    rw [← this, jacobiSym.mod_left, show (α : ℤ) % ((3 : ℕ) : ℤ) = 1 by omega]
    norm_num
  · have h32 : α % 3 = 2 := by
      have : α % 3 ≠ 1 := fun h => by have := hR.mp h; omega
      omega
    exact jac_three_eq_one h4 h32

/-- For `sqf(a) ∈ {5, 15}`, `4a ∣ q`, `α` prime to `q` with `J(a | α) = 1` and (R1): `α ≡ ±1 (mod 5)`. -/
lemma alpha_mod5 {a q α : ℕ} (ha : 1 ≤ a) (hs : sqfPart a = 5 ∨ sqfPart a = 15) (hq : 4 * a ∣ q)
    (hαq : Nat.Coprime α q) (hJ : jacobiSym (a : ℤ) α = 1)
    (h1 : 3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) : α % 5 = 1 ∨ α % 5 = 4 := by
  obtain ⟨b, hb0, hab⟩ := sqf_decomp ha
  generalize hsd : sqfPart a = s at hab hs
  have hbq : b ∣ q := (show b ∣ 4 * a from ⟨4 * s * b, by rw [hab]; ring⟩).trans hq
  have hbα : Nat.Coprime b α := (Nat.Coprime.coprime_dvd_left hbq hαq.symm)
  have h4q : 4 ∣ q := (Dvd.intro a rfl).trans hq
  have h5a : 5 ∣ a := by
    rw [hab]; rcases hs with hs | hs <;> rw [hs]
    · exact Dvd.dvd.mul_right (dvd_refl 5) _
    · exact Dvd.dvd.mul_right (by norm_num) _
  have h5q : 5 ∣ q := (h5a.trans (Dvd.intro_left 4 rfl)).trans hq
  have hα0 : α % 5 ≠ 0 := by
    intro h0
    have : 5 ∣ Nat.gcd α q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) h5q
    rw [hαq] at this; omega
  have hαodd : Odd α := by
    have h2 : ¬ 2 ∣ α := by
      intro h2
      have : 2 ∣ Nat.gcd α q := Nat.dvd_gcd h2 (dvd_trans (by norm_num) h4q)
      rw [hαq] at this; omega
    rw [Nat.odd_iff]; omega
  rw [jac_sqf hab hbα] at hJ
  have key : jacobiSym (5 : ℤ) α = 1 := by
    rcases hs with hs | hs
    · rw [hs] at hJ; exact_mod_cast hJ
    · rw [hs] at hJ
      have h3q : 3 ∣ q := by
        have h3a : 3 ∣ a := by rw [hab, hs]; exact Dvd.dvd.mul_right (by norm_num) _
        exact (h3a.trans (Dvd.intro_left 4 rfl)).trans hq
      have hα3 : α % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ Nat.gcd α q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) h3q
        rw [hαq] at this; omega
      have hR := h1 h3q
      unfold Nat.ModEq at hR
      have e15 : ((15 : ℕ) : ℤ) = 3 * 5 := by norm_num
      rw [e15, jacobiSym.mul_left, jac_three_of_R1 hαodd hα3 (by omega), one_mul] at hJ
      exact hJ
  rw [jac_five_left hαodd] at key
  by_contra hne
  have : α % 5 = 2 ∨ α % 5 = 3 := by omega
  rw [jac_mod5_neg this] at key
  norm_num at key

/-- **Lemma 7.7 of the paper for `sqf(a) ∈ {5, 15}`** (case `F = {5}` of its proof): with (R1) and (R2), `α` is a product of
`k = 2` or `3` admissible units with `J(a | u) = 1`. -/
theorem residues_fwd_five (h94 : PW2a.Res94) {a q α : ℕ} (ha : 1 ≤ a) (hq0 : 0 < q) (hq : 4 * a ∣ q)
    (hαq : Nat.Coprime α q) (hJ : jacobiSym (a : ℤ) α = 1) (hs : sqfPart a = 5 ∨ sqfPart a = 15)
    (h1 : 3 ∣ q → (α ≡ 1 [MOD 3] ↔ α ≡ 1 [MOD 4])) (h2 : α ≡ 1 [MOD 5] ↔ α ≡ 1 [MOD 4]) :
    ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ ∃ u : Fin k → ℕ,
      (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) ∧ ∏ i, u i ≡ α [MOD q] := by
  have hα5 := alpha_mod5 ha hs hq hαq hJ h1
  have h4q : 4 ∣ q := (Dvd.intro a rfl).trans hq
  obtain ⟨b, hb0, hab⟩ := sqf_decomp ha
  have h5a : 5 ∣ a := by
    rw [hab]; rcases hs with hs | hs <;> rw [hs]
    · exact Dvd.dvd.mul_right (dvd_refl 5) _
    · exact Dvd.dvd.mul_right (by norm_num) _
  have h5q : 5 ∣ q := (h5a.trans (Dvd.intro_left 4 rfl)).trans hq
  -- q = 5^f * q2
  obtain ⟨f, hf⟩ : ∃ f, f = q.factorization 5 := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q2, q2 = q / 5 ^ q.factorization 5 := ⟨_, rfl⟩
  have hqdec : 5 ^ f * q2 = q := by rw [hf, hq2]; exact Nat.ordProj_mul_ordCompl_eq_self q 5
  have hcop : Nat.Coprime (5 ^ f) q2 := by
    have := Nat.coprime_ordCompl (by norm_num : Nat.Prime 5) hq0.ne'
    rw [← hq2] at this
    exact Nat.Coprime.pow_left f this
  have hf1 : 1 ≤ f := by
    rw [hf]; exact ((by norm_num : Nat.Prime 5).dvd_iff_one_le_factorization hq0.ne').mp h5q
  have hM5 : 5 ≤ 5 ^ f := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ f := Nat.pow_le_pow_right (by norm_num) hf1
  have h5f : 5 ∣ 5 ^ f := dvd_pow_self 5 (by omega)
  have hq2pos : 0 < q2 := by
    rcases Nat.eq_zero_or_pos q2 with h | h
    · rw [h] at hqdec; omega
    · exact h
  have h4q2 : 4 ∣ q2 := by
    have hc4 : Nat.Coprime 4 (5 ^ f) := by
      have : Nat.Coprime (2 ^ 2) (5 ^ f) := Nat.Coprime.pow 2 f (by norm_num)
      simpa using this
    have : 4 ∣ 5 ^ f * q2 := by rw [hqdec]; exact h4q
    exact hc4.dvd_of_dvd_mul_left this
  have hαq2 : Nat.Coprime α q2 := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hqdec) hαq
  have hα2 : Int.gcd (α : ℤ) q2 = 1 := by rw [Int.gcd_natCast_natCast]; exact hαq2
  have hR1' : 3 ∣ q2 → ((α : ℤ) ≡ 1 [ZMOD 3] ↔ (α : ℤ) ≡ 1 [ZMOD 4]) := by
    intro h3
    have e3 : (α : ℤ) ≡ 1 [ZMOD 3] ↔ α ≡ 1 [MOD 3] := zmod_one_iff
    have e4 : (α : ℤ) ≡ 1 [ZMOD 4] ↔ α ≡ 1 [MOD 4] := zmod_one_iff
    rw [e3, e4]
    exact h1 (h3.trans (Dvd.intro_left _ hqdec))
  obtain ⟨k, hk, v, hv, hprod⟩ := h94 q2 hq2pos (α : ℤ) hα2 (PW2a.lemma77_rep h4q2 hq2pos hα2 hR1')
  have hvg : ∀ i, Int.gcd (v i) q2 = 1 := by
    intro i
    have := (hv i).1
    rwa [PW2a.lcm_four h4q2] at this
  obtain ⟨vn, hvn, hvnp⟩ := natrep_family hq2pos v hvg
  have hadm2 : ∀ i, IsAdmissible q2 (vn i) := by
    intro i
    refine adm_of_int h4q2 (hvn i).1 (hvn i).2 (hv i).2.1 ?_
    intro ℓ hℓ hℓ2 hℓq hcon
    apply (hv i).2.2 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓq, hq2pos.ne'⟩) hℓ2
    have := (Int.modEq_iff_dvd).mp hcon.symm
    simpa using this
  have hvp := hvnp α hprod
  -- the residues modulo 5^f
  set M : ℕ := 5 ^ f with hM
  have hM1 : 1 ≤ M := by omega
  have hMm1 : (M - 1) % 5 = 4 := by omega
  have hcast : ((M - 1 : ℕ) : ZMod M) = -1 := cast_pred_zmod hM1
  have hα4 : ∀ {j : ℕ}, j < 2 → ∀ {x : ℕ}, x % 5 = 4 → x ≡ x [MOD M] := fun _ _ _ => rfl
  clear hα4
  have hunit : ∀ (x y n : ℕ), IsAdmissible q2 x → y % 5 = 4 → n ≡ x [MOD q2] → n ≡ y [MOD M] →
      IsAdmissible q n ∧ jacobiSym (a : ℤ) n = 1 := fun x y n hx hy hn1 hn2 =>
    five_unit ha hs hq hqdec hf1 h4q2 hx hy hn1 hn2
  have hk4 : ∀ (u : Fin k → ℕ), (∀ i, u i % 4 = 3) → ∏ i, u i ≡ α [MOD q] → k = if α ≡ 1 [MOD 4] then 2 else 3 :=
    fun u hu hp => k_of_prod hk h4q u hu hp
  rcases hk with rfl | rfl
  · -- k = 2: α ≡ 1 (mod 4), hence (R2) gives α ≡ 1 (mod 5)
    obtain ⟨u0, hu0a, hu0b⟩ := crt_pair hcop (M - 1) (vn 0)
    obtain ⟨u1, hu1a, hu1b⟩ := crt_pair hcop ((M - 1) * α) (vn 1)
    have hα41 : α ≡ 1 [MOD 4] := by
      have hp4 : vn 0 * vn 1 ≡ α [MOD 4] := by
        have := (hvp.of_dvd h4q2)
        rwa [Fin.prod_univ_two] at this
      have := (hadm2 0).2.1
      have := (hadm2 1).2.1
      unfold Nat.ModEq at hp4 ⊢
      rw [Nat.mul_mod] at hp4
      rw [(hadm2 0).2.1, (hadm2 1).2.1] at hp4
      omega
    have hα51 : α % 5 = 1 := by
      have := h2.mpr hα41
      unfold Nat.ModEq at this; omega
    have hy1 : ((M - 1) * α) % 5 = 4 := by
      rw [Nat.mul_mod, hMm1, hα51]
    obtain ⟨hA0, hJ0⟩ := hunit (vn 0) (M - 1) u0 (hadm2 0) hMm1 hu0b hu0a
    obtain ⟨hA1, hJ1⟩ := hunit (vn 1) ((M - 1) * α) u1 (hadm2 1) hy1 hu1b hu1a
    refine ⟨2, Or.inl rfl, ![u0, u1], fun i => ?_, ?_⟩
    · fin_cases i
      · exact ⟨hA0, hJ0⟩
      · exact ⟨hA1, hJ1⟩
    · simp only [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hqdec]
      refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
      · -- modulo 5^f
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        have e0 : ((u0 : ℕ) : ZMod M) = ((M - 1 : ℕ) : ZMod M) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu0a
        have e1 : ((u1 : ℕ) : ZMod M) = (((M - 1) * α : ℕ) : ZMod M) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu1a
        push_cast at e0 e1 ⊢
        rw [e0, e1, hcast]
        ring
      · -- modulo q2
        have e0 : u0 * u1 ≡ vn 0 * vn 1 [MOD q2] := hu0b.mul hu1b
        have := hvp
        rw [Fin.prod_univ_two] at this
        exact e0.trans this
  · -- k = 3: α ≡ 3 (mod 4), hence α ≢ 1 (mod 5), so α ≡ 4 (mod 5)
    obtain ⟨u0, hu0a, hu0b⟩ := crt_pair hcop (M - 1) (vn 0)
    obtain ⟨u1, hu1a, hu1b⟩ := crt_pair hcop (M - 1) (vn 1)
    obtain ⟨u2, hu2a, hu2b⟩ := crt_pair hcop α (vn 2)
    have hα43 : α % 4 = 3 := by
      have hp4 : vn 0 * vn 1 * vn 2 ≡ α [MOD 4] := by
        have := (hvp.of_dvd h4q2)
        rwa [Fin.prod_univ_three] at this
      unfold Nat.ModEq at hp4
      rw [Nat.mul_mod, Nat.mul_mod (vn 0), (hadm2 0).2.1, (hadm2 1).2.1, (hadm2 2).2.1] at hp4
      omega
    have hα54 : α % 5 = 4 := by
      have : ¬ α ≡ 1 [MOD 5] := fun h => by
        have := h2.mp h; unfold Nat.ModEq at this; omega
      unfold Nat.ModEq at this
      omega
    obtain ⟨hA0, hJ0⟩ := hunit (vn 0) (M - 1) u0 (hadm2 0) hMm1 hu0b hu0a
    obtain ⟨hA1, hJ1⟩ := hunit (vn 1) (M - 1) u1 (hadm2 1) hMm1 hu1b hu1a
    obtain ⟨hA2, hJ2⟩ := hunit (vn 2) α u2 (hadm2 2) hα54 hu2b hu2a
    refine ⟨3, Or.inr rfl, ![u0, u1, u2], fun i => ?_, ?_⟩
    · fin_cases i
      · exact ⟨hA0, hJ0⟩
      · exact ⟨hA1, hJ1⟩
      · exact ⟨hA2, hJ2⟩
    · simp only [Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← hqdec]
      refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
      · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        have e0 : ((u0 : ℕ) : ZMod M) = ((M - 1 : ℕ) : ZMod M) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu0a
        have e1 : ((u1 : ℕ) : ZMod M) = ((M - 1 : ℕ) : ZMod M) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu1a
        have e2 : ((u2 : ℕ) : ZMod M) = ((α : ℕ) : ZMod M) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu2a
        push_cast at e0 e1 e2 ⊢
        rw [e0, e1, e2, hcast]
        ring
      · have e0 : u0 * u1 * u2 ≡ vn 0 * vn 1 * vn 2 [MOD q2] := (hu0b.mul hu1b).mul hu2b
        have := hvp
        rw [Fin.prod_univ_three] at this
        exact e0.trans this

end PW5
