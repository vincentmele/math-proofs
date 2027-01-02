import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1
import PWRes2

/-!
# Stage 5c (3): the forward part of Lemma 7.7 in the form of the Prove2Me mission

From the integer form `PW2a.L77Concl` (every base with `AStruct a`, stage 5c (2)) to natural-number units
`Fin (if α ≡ 1 (mod 4) then 2 else 3) → ℕ`, and the new construction for `sqf(a) ∈ {5, 15}` (the paper, Lemma 7.7, case `F = {5}`),
which applies Lemma 7.7 with `a = 1` (`Res94`, paper 242's `lemma_9_4_residues`) at the part of `q` prime to 5 and puts the
components `≡ -1 (mod 5^f)` at 5.
-/

namespace PW5

open PomeranceWagstaffBases

lemma zmod_one_iff {x n : ℕ} : (x : ℤ) ≡ 1 [ZMOD n] ↔ x ≡ 1 [MOD n] := by
  simpa using (Int.natCast_modEq_iff (a := x) (b := 1) (n := n))

/-- `k = 2` or `3` is `if α ≡ 1 (mod 4) then 2 else 3`, for `k` units `≡ 3 (mod 4)` with product `≡ α` modulo a multiple of 4. -/
lemma k_of_prod {k q α : ℕ} (hk : k = 2 ∨ k = 3) (h4q : 4 ∣ q) (u : Fin k → ℕ) (hu4 : ∀ i, u i % 4 = 3)
    (hp : ∏ i, u i ≡ α [MOD q]) : k = if α ≡ 1 [MOD 4] then 2 else 3 := by
  have hp4 : ∏ i, u i ≡ α [MOD 4] := hp.of_dvd h4q
  unfold Nat.ModEq at hp4
  rcases hk with rfl | rfl
  · rw [Fin.prod_univ_two, Nat.mul_mod, hu4 0, hu4 1] at hp4
    rw [if_pos]
    unfold Nat.ModEq; omega
  · rw [Fin.prod_univ_three, Nat.mul_mod, Nat.mul_mod (u 0), hu4 0, hu4 1, hu4 2] at hp4
    rw [if_neg]
    unfold Nat.ModEq; omega

/-- Natural representatives of a family of integers prime to `q`. -/
lemma natrep_family {k q : ℕ} (hq0 : 0 < q) (v : Fin k → ℤ) (hv : ∀ i, Int.gcd (v i) q = 1) :
    ∃ n : Fin k → ℕ, (∀ i, Nat.Coprime (n i) q ∧ v i ≡ (n i : ℤ) [ZMOD q]) ∧
      ∀ α : ℕ, ∏ i, v i ≡ (α : ℤ) [ZMOD q] → ∏ i, n i ≡ α [MOD q] := by
  have hex : ∀ i, ∃ n : ℕ, Nat.Coprime n q ∧ v i ≡ (n : ℤ) [ZMOD q] := fun i => PW2a.exists_natrep hq0 (hv i)
  choose n hncop hnmod using hex
  refine ⟨n, fun i => ⟨hncop i, hnmod i⟩, fun α hα => ?_⟩
  apply (Int.natCast_modEq_iff).mp
  push_cast
  refine Int.ModEq.trans ?_ hα
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  exact Finset.prod_congr rfl (fun i _ => by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hnmod i)
    simpa using this.symm)

/-- An integer family with the admissibility conditions gives natural units. -/
lemma adm_of_int {q u : ℕ} {v : ℤ} (h4q : 4 ∣ q) (hc : Nat.Coprime u q) (hvu : v ≡ (u : ℤ) [ZMOD q])
    (h4 : v ≡ 3 [ZMOD 4]) (hl : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q → ¬ (v ≡ 1 [ZMOD ℓ])) : IsAdmissible q u := by
  refine ⟨hc, ?_, ?_⟩
  · have h1 : (u : ℤ) ≡ 3 [ZMOD 4] := (hvu.of_dvd (by exact_mod_cast h4q)).symm.trans h4
    unfold Int.ModEq at h1; omega
  · intro ℓ hℓ hℓ2 hℓq hcon
    apply hl ℓ hℓ hℓ2 hℓq
    exact (hvu.of_dvd (by exact_mod_cast hℓq)).trans (zmod_one_iff.mpr hcon)

/-- From the integer form to the form of the Prove2Me mission. -/
theorem kit_of_int {a q α : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (h : PW2a.L77Concl a q hq hq0 (α : ℤ)) :
    ∃ u : Fin (if α ≡ 1 [MOD 4] then 2 else 3) → ℕ,
      (∀ i, IsAdmissible q (u i) ∧ jacobiSym (a : ℤ) (u i) = 1) ∧ ∏ i, u i ≡ α [MOD q] := by
  obtain ⟨k, hk, v, hv, hp⟩ := h
  have h4q : 4 ∣ q := (Dvd.intro a rfl).trans hq
  obtain ⟨n, hn, hnp⟩ := natrep_family hq0 v (fun i => (hv i).1.1)
  have hadm : ∀ i, IsAdmissible q (n i) := fun i =>
    adm_of_int h4q (hn i).1 (hn i).2 (hv i).1.2.1 (hv i).1.2.2
  have hJ : ∀ i, jacobiSym (a : ℤ) (n i) = 1 := by
    intro i
    have h1 := PW2a.chiA_int_eq hq hq0 (hn i).1 (hn i).2
    rw [(hv i).2] at h1
    exact_mod_cast h1.symm
  have hprod := hnp α hp
  have hkeq := k_of_prod hk h4q n (fun i => (hadm i).2.1) hprod
  subst hkeq
  exact ⟨n, fun i => ⟨hadm i, hJ i⟩, hprod⟩

lemma crt_pair {m1 m2 : ℕ} (h : Nat.Coprime m1 m2) (x y : ℕ) : ∃ n : ℕ, n ≡ x [MOD m1] ∧ n ≡ y [MOD m2] :=
  ⟨(Nat.chineseRemainder h x y).1, (Nat.chineseRemainder h x y).2⟩

lemma cast_pred_zmod {M : ℕ} (hM : 1 ≤ M) : ((M - 1 : ℕ) : ZMod M) = -1 := by
  rw [Nat.cast_sub hM, ZMod.natCast_self]; simp

/-- `J(a | n) = 1` for an admissible `n ≡ 4 (mod 5)` when `sqf(a) ∈ {5, 15}` and `4a ∣ q`. -/
lemma jac_of_adm5 {a q n : ℕ} (ha : 1 ≤ a) (hs : sqfPart a = 5 ∨ sqfPart a = 15) (hq : 4 * a ∣ q)
    (h : IsAdmissible q n) (h5 : n % 5 = 4) : jacobiSym (a : ℤ) n = 1 := by
  obtain ⟨b, hb0, hab⟩ := sqf_decomp ha
  generalize hsd : sqfPart a = s at hab hs
  have hbq : b ∣ q := (show b ∣ 4 * a from ⟨4 * s * b, by rw [hab]; ring⟩).trans hq
  have hbn : Nat.Coprime b n := (Nat.Coprime.coprime_dvd_left hbq h.1.symm)
  rw [jac_sqf hab hbn]
  have hu4 : n % 4 = 3 := h.2.1
  have hnodd : Odd n := by rw [Nat.odd_iff]; omega
  have h5' : jacobiSym (5 : ℤ) n = 1 := by
    rw [jac_five_left hnodd]; exact jac_mod5_pos (Or.inr h5)
  rcases hs with hs | hs
  · rw [hs]; exact_mod_cast h5'
  · rw [hs]
    have h3q : 3 ∣ q := by
      have h3a : 3 ∣ a := by rw [hab, hs]; exact Dvd.dvd.mul_right (by norm_num) _
      exact (h3a.trans (Dvd.intro_left 4 rfl)).trans hq
    have e15 : ((15 : ℕ) : ℤ) = 3 * 5 := by norm_num
    rw [e15, jacobiSym.mul_left, jac_three_eq_one hu4 (adm_mod3 h h3q), one_mul, h5']

/-- A unit modulo `q = 5^f q₂` from a unit modulo `q₂` and a residue `≡ 4 (mod 5)` modulo `5^f`. -/
lemma five_unit {a q q2 f x y n : ℕ} (ha : 1 ≤ a) (hs : sqfPart a = 5 ∨ sqfPart a = 15) (hq : 4 * a ∣ q)
    (hqdec : 5 ^ f * q2 = q) (hf : 1 ≤ f) (h4q2 : 4 ∣ q2) (hx : IsAdmissible q2 x) (hy : y % 5 = 4)
    (hn1 : n ≡ x [MOD q2]) (hn2 : n ≡ y [MOD 5 ^ f]) :
    IsAdmissible q n ∧ jacobiSym (a : ℤ) n = 1 := by
  have h5f : 5 ∣ 5 ^ f := dvd_pow_self 5 (by omega)
  have hn5 : n % 5 = 4 := by
    have := hn2.of_dvd h5f
    unfold Nat.ModEq at this; omega
  have hadm : IsAdmissible q n := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hqdec]
      refine Nat.Coprime.mul_right ?_ ?_
      · apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]
        omega
      · unfold Nat.Coprime; rw [hn1.gcd_eq]; exact hx.1
    · have := hn1.of_dvd h4q2
      unfold Nat.ModEq at this
      rw [this]; exact hx.2.1
    · intro ℓ hℓ hℓ2 hℓq hcon
      rw [← hqdec] at hℓq
      rcases (Nat.Prime.dvd_mul hℓ).mp hℓq with h1 | h1
      · have h55 : ℓ = 5 := (Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp (hℓ.dvd_of_dvd_pow h1)
        subst h55
        unfold Nat.ModEq at hcon; omega
      · exact hx.2.2 ℓ hℓ hℓ2 h1 ((hn1.of_dvd h1).symm.trans hcon)
  exact ⟨hadm, jac_of_adm5 ha hs hq hadm hn5⟩

end PW5
