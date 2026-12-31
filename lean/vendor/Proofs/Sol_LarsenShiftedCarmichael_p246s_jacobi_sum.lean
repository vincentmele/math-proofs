/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246s_jacobi_sum`, Prove2Me theorem 2219dcdd-27f4-56a1-beea-41a1b9283923
  https://prove2.me/theorems/2219dcdd-27f4-56a1-beea-41a1b9283923
Submission 5b38aba7-2fb8-4b78-b79e-ed3d1913824c by vincentmele,
  submitted 2026-12-29 23:15 UTC, accepted 2026-12-29 23:17 UTC.
Statement by vincentmele, published 2026-12-29 23:10 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 23:17 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_jacobi_sum`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace S6Jac

/-- An odd `g` with `(v/g) = -1` (`v ≠ 1` squarefree). -/
private lemma exists_odd_neg (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) :
    ∃ g : ℕ, Odd g ∧ jacobiSym v g = -1 := by
  have hv0 : v ≠ 0 := hv.ne_zero
  by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ∣ v.natAbs ∧ p ≠ 2
  · obtain ⟨p, hp, hpv, hp2⟩ := hodd
    have := Fact.mk hp
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    -- v = p * u with p ∤ u
    have hpvz : (p : ℤ) ∣ v := Int.natCast_dvd.mpr hpv
    obtain ⟨u, hu⟩ := hpvz
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hv0 hu
    have hpu : ¬ (p : ℤ) ∣ u := by
      rintro ⟨w, rfl⟩
      have : (p : ℤ) * p ∣ v := ⟨w, by rw [hu]; ring⟩
      have h1 := hv (p : ℤ) this
      rw [Int.isUnit_iff] at h1
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      omega
    -- a non-residue modulo p
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
    have hJa : jacobiSym (a.val : ℤ) p = -1 := by
      rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
      simpa using ha
    -- the CRT number
    have hcop : Nat.Coprime p (4 * u.natAbs) := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h4 | hu'
      · have : p ∣ 2 ^ 2 := by simpa using h4
        have := Nat.Prime.dvd_of_dvd_pow hp this
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      · exact hpu (Int.natCast_dvd.mpr hu')
    set g : ℕ := (Nat.chineseRemainder hcop.symm 1 a.val : ℕ) with hg
    have hg1 : g ≡ 1 [MOD 4 * u.natAbs] := (Nat.chineseRemainder hcop.symm 1 a.val).2.1
    have hg2 : g ≡ a.val [MOD p] := (Nat.chineseRemainder hcop.symm 1 a.val).2.2
    have hun : 1 ≤ u.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hu0)
    have hg4 : g % 4 = 1 := by
      have := Nat.ModEq.of_mul_right u.natAbs hg1
      exact this
    have hgodd : Odd g := Nat.odd_iff.mpr (by omega)
    refine ⟨g, hgodd, ?_⟩
    rw [hu, jacobiSym.mul_left]
    have hJu : jacobiSym u g = 1 := by
      rw [jacobiSym.mod_right u hgodd]
      have : g % (4 * u.natAbs) = 1 := by
        rw [hg1]; exact Nat.mod_eq_of_lt (by omega)
      rw [this, jacobiSym.one_right]
    have hJp : jacobiSym (p : ℤ) g = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hpodd hg4]
      rw [← hJa]
      apply jacobiSym.mod_left'
      have : ((g : ℤ) % (p : ℤ)) = (((g % p : ℕ)) : ℤ) := by push_cast; rfl
      rw [this, hg2]
      push_cast; rfl
    rw [hJu, hJp]; ring
  · push_neg at hodd
    -- v.natAbs ∈ {1, 2}
    have hm : v.natAbs = 1 ∨ v.natAbs = 2 := by
      have hsq : Squarefree v.natAbs := Int.squarefree_natAbs.mpr hv
      have hne : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
      by_contra hcon
      push_neg at hcon
      have h4 : ¬ 4 ∣ v.natAbs := by
        intro h
        have : 2 * 2 ∣ v.natAbs := by simpa using h
        have := hsq 2 this
        simp at this
      have hmin := Nat.minFac_prime hcon.1
      have hmd := Nat.minFac_dvd v.natAbs
      have h2 : v.natAbs.minFac = 2 := by
        by_contra h; exact h (hodd _ hmin hmd)
      obtain ⟨k, hk⟩ : 2 ∣ v.natAbs := h2 ▸ hmd
      have hk1 : k ≠ 1 := by intro h; apply hcon.2; omega
      have hk0 : k ≠ 0 := by intro h; apply hne; omega
      have hkodd : ¬ 2 ∣ k := by
        rintro ⟨l, rfl⟩; exact h4 ⟨l, by omega⟩
      have hkm := Nat.minFac_prime hk1
      have := hodd k.minFac hkm (by rw [hk]; exact Dvd.dvd.mul_left (Nat.minFac_dvd k) 2)
      exact hkodd (this ▸ Nat.minFac_dvd k)
    rcases Int.natAbs_eq v with h | h <;> rcases hm with hm | hm <;> rw [hm] at h <;>
      simp only [Nat.cast_one, Nat.cast_ofNat] at h
    · exact absurd h hv1
    · exact ⟨3, by decide, by rw [h]; norm_num⟩
    · exact ⟨3, by decide, by rw [h]; norm_num⟩
    · exact ⟨5, by decide, by rw [h]; norm_num⟩

private lemma odd_of_coprime_even {a W : ℕ} (hW2 : 2 ∣ W) (ha : Nat.Coprime a W) : Odd a := by
  rw [Nat.odd_iff]
  have : Nat.Coprime a 2 := Nat.Coprime.coprime_dvd_right hW2 ha
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · exfalso
    have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero h
    have := Nat.Coprime.coprime_dvd_left h2 this
    norm_num at this
  · exact h

private lemma cop_mod (m n : ℕ) : Nat.Coprime (m % n) n ↔ Nat.Coprime m n := by
  unfold Nat.Coprime; rw [← Nat.gcd_rec n m, Nat.gcd_comm]

private lemma jac_mod (v : ℤ) (W : ℕ) (h4 : 4 * v.natAbs ∣ W) (hW2 : 2 ∣ W) (k : ℕ) (hk : Odd k) :
    jacobiSym v (k % W) = jacobiSym v k := by
  have hodd : Odd (k % W) := by
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd k hW2]; exact Nat.odd_iff.mp hk
  rw [jacobiSym.mod_right v hodd, jacobiSym.mod_right v hk, Nat.mod_mod_of_dvd k h4]

end S6Jac

open S6Jac in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246s_jacobi_sum (v : ℤ) (hv : Squarefree v) (hv1 : v ≠ 1) (W : ℕ) (hW : 0 < W)
    (hWv : 8 * v ∣ (W : ℤ)) :
    ∑ a ∈ (Finset.range W).filter (fun a => Nat.Coprime a W), jacobiSym v a = 0 := by
  have hv0 : v ≠ 0 := hv.ne_zero
  have h4 : 4 * v.natAbs ∣ W := by
    have h : (4 * v : ℤ) ∣ (W : ℤ) := (Dvd.intro 2 (by ring)).trans hWv
    have h' := Int.natAbs_dvd_natAbs.mpr h
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h'
  have hW2 : 2 ∣ W := (Dvd.intro (2 * v.natAbs) (by ring)).trans h4
  have hW1 : 1 < W := by
    have := Nat.le_of_dvd hW h4
    have : 1 ≤ v.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv0)
    omega
  obtain ⟨g, hgodd, hgJ⟩ := exists_odd_neg v hv hv1
  -- g is prime to 4|v|
  have hgv : Nat.Coprime g (4 * v.natAbs) := by
    have hgcd : Int.gcd v g = 1 := by
      by_contra h
      have : jacobiSym v g = 0 := by
        haveI : NeZero g := ⟨by rintro rfl; simp at hgodd⟩
        exact jacobiSym.eq_zero_iff_not_coprime.mpr h
      rw [this] at hgJ; norm_num at hgJ
    have h1 : Nat.Coprime g v.natAbs := by
      rw [Int.gcd_eq_natAbs] at hgcd; simpa [Nat.Coprime, Nat.gcd_comm] using hgcd
    have h2 : Nat.Coprime g 4 := by
      have : Nat.Coprime g 2 := Nat.coprime_two_right.mpr hgodd
      simpa using Nat.Coprime.pow_right 2 this
    exact Nat.Coprime.mul_right h2 h1
  -- a prime p > W in the class of g modulo 4|v|
  obtain ⟨p, hpW, hp, hpg⟩ := Nat.forall_exists_prime_gt_and_modEq W
    (by omega : 4 * v.natAbs ≠ 0) hgv
  have hpodd : Odd p := by
    rw [Nat.odd_iff]
    have := Nat.ModEq.of_mul_right v.natAbs hpg
    have h2 : p % 4 = g % 4 := this
    have := Nat.odd_iff.mp hgodd
    omega
  have hJp : jacobiSym v p = -1 := by
    rw [jacobiSym.mod_right v hpodd, hpg, ← jacobiSym.mod_right v hgodd, hgJ]
  have hpcop : Nat.Coprime p W := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h; have := Nat.le_of_dvd hW h; omega
  set g' : ℕ := p % W with hg'
  have hg'cop : Nat.Coprime g' W := (cop_mod _ W).mpr hpcop
  have hg'J : jacobiSym v g' = -1 := by rw [hg', jac_mod v W h4 hW2 p hpodd, hJp]
  have hg'odd : Odd g' := odd_of_coprime_even hW2 hg'cop
  obtain ⟨h', -, hh'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hg'cop hW1
  have hh'cop : Nat.Coprime h' W := by
    apply Nat.Coprime.coprime_dvd_left (dvd_refl h')
    have : Nat.Coprime (g' * h') W := by
      rw [← cop_mod _ W, hh']; exact Nat.coprime_one_left W
    exact Nat.Coprime.coprime_mul_left this
  set U := (Finset.range W).filter (fun a => Nat.Coprime a W) with hU
  have hmemU : ∀ a, a ∈ U ↔ a < W ∧ Nat.Coprime a W := by
    intro a; simp [hU, Finset.mem_filter, Finset.mem_range]
  have hperm : ∑ a ∈ U, jacobiSym v ((a * g') % W) = ∑ b ∈ U, jacobiSym v b := by
    apply Finset.sum_nbij' (fun a => (a * g') % W) (fun b => (b * h') % W)
    · intro a ha
      obtain ⟨_, hac⟩ := (hmemU a).mp ha
      exact (hmemU _).mpr ⟨Nat.mod_lt _ hW,
        (cop_mod _ W).mpr (Nat.Coprime.mul_left hac hg'cop)⟩
    · intro b hb
      obtain ⟨_, hbc⟩ := (hmemU b).mp hb
      exact (hmemU _).mpr ⟨Nat.mod_lt _ hW,
        (cop_mod _ W).mpr (Nat.Coprime.mul_left hbc hh'cop)⟩
    · intro a ha
      obtain ⟨haW, _⟩ := (hmemU a).mp ha
      rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, hh', mul_one, Nat.mod_mod, Nat.mod_eq_of_lt haW]
    · intro b hb
      obtain ⟨hbW, _⟩ := (hmemU b).mp hb
      have : g' * h' = h' * g' := mul_comm _ _
      rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, ← this, hh', mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt hbW]
    · intro a _; rfl
  have hterm : ∀ a ∈ U, jacobiSym v ((a * g') % W) = -jacobiSym v a := by
    intro a ha
    obtain ⟨_, hac⟩ := (hmemU a).mp ha
    have haodd : Odd a := odd_of_coprime_even hW2 hac
    have hag : Odd (a * g') := haodd.mul hg'odd
    haveI : NeZero a := ⟨by rintro rfl; have := Nat.odd_iff.mp haodd; omega⟩
    haveI : NeZero g' := ⟨by intro h0; have := Nat.odd_iff.mp hg'odd; omega⟩
    rw [jac_mod v W h4 hW2 _ hag, jacobiSym.mul_right, hg'J]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib] at hperm
  linarith
