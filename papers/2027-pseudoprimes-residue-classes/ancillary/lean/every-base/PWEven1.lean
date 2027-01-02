import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3

/-!
# Stage 5d (9): one insertion of an auxiliary prime, for the classes with `g` even (the paper, Theorem 9.1, Step 1)

The inner block of `PW2a.reduc_even` (stage 3, `P4b_reduc.lean`, the branch where (R1) fails), for an arbitrary state `EvS` and an arbitrary prime datum
`(p₀, L')`: `p₀ ∤ a`, `J(a | p₀) = 1`, `a^{L'} ≡ 1 (mod p₀)`, `L'` prime to the current modulus.  In stage 3 the datum came from Lemma 7.9' (`L' = k`).
-/

namespace PW2a

/-- The data of Step 1 after some auxiliary primes: the current class is `t` modulo `m/g`, `D` is the product of the auxiliary primes and of
`u`, `L` is a multiple of `ℓ_a((gD)_a)`. -/
def EvS (a r m g D t L : ℕ) : Prop :=
  0 < D ∧ D * t ≡ r / g [MOD m / g] ∧ Nat.Coprime t (m / g) ∧ L ≠ 0 ∧ ell a (coprimePart a (g * D)) ∣ L ∧
    g * D * t ≡ 1 [MOD L] ∧ Nat.Coprime t (2 * a) ∧ (g * D) / coprimePart a (g * D) ∣ a ∧
    jacobiSym (a : ℤ) t = 1

/-- The modulus of (R★): `lcm(m/g, L, 4a)`. -/
def Q0 (a m g L : ℕ) : ℕ := Nat.lcm (Nat.lcm (m / g) L) (4 * a)

lemma Q0_dvd_A {a m g L : ℕ} : m / g ∣ Q0 a m g L := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
lemma Q0_dvd_L {a m g L : ℕ} : L ∣ Q0 a m g L := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
lemma Q0_dvd_4a {a m g L : ℕ} : 4 * a ∣ Q0 a m g L := Nat.dvd_lcm_right _ _

lemma Q0_pos {a m g L : ℕ} (ha : 0 < a) (hA : m / g ≠ 0) (hL : L ≠ 0) : 0 < Q0 a m g L :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero hA hL) (by omega))

/-- One insertion of an auxiliary prime. -/
theorem ev_step {a r m g D t L p0 L' : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hg0 : 0 < g) (hgm : g ∣ m)
    (hS : EvS a r m g D t L) (hp0 : p0.Prime) (hp0a : ¬ p0 ∣ a) (hp0odd : p0 % 2 = 1)
    (hJp : jacobiSym (a : ℤ) p0 = 1) (hbound : Q0 a m g L * (g * D) < p0)
    (hL'pos : 0 < L') (hL'p : L' < p0) (hL'cop : Nat.Coprime L' (Q0 a m g L * (g * D)))
    (hord : a ^ L' ≡ 1 [MOD p0]) :
    ∃ t1, EvS a r m g (D * p0) t1 (L * L') ∧ p0 * t1 ≡ t [MOD Q0 a m g L] := by
  obtain ⟨hD0, htA, htcA, hL0, hLell, htL, hta, hcg, hJt⟩ := hS
  have ha0 : 0 < a := by omega
  have hA0 : m / g ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hgm
    rw [h] at this; omega
  have hq0pos := Q0_pos ha0 hA0 hL0
  set q0 := Q0 a m g L with hq0
  have hG0pos : 0 < g * D := Nat.mul_pos hg0 hD0
  have hp0q0 : Nat.Coprime p0 q0 := (coprime_of_le hp0 hq0pos (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hG0pos) hbound)).symm
  have hL'q0 : Nat.Coprime L' q0 := Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hL'cop
  have hL'G : Nat.Coprime L' (g * D) := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hL'cop
  have hL'L : Nat.Coprime L' L := Nat.Coprime.coprime_dvd_right Q0_dvd_L hL'q0
  have hp0L' : Nat.Coprime p0 L' := (coprime_of_le hp0 hL'pos hL'p).symm
  have hG1L' : Nat.Coprime (g * D * p0) L' := Nat.Coprime.mul_left hL'G.symm hp0L'
  have hG0p0 : Nat.Coprime (coprimePart a (g * D)) p0 := by
    have hle : coprimePart a (g * D) ≤ g * D := Nat.le_of_dvd hG0pos (cp_dvd_self hG0pos.ne').1
    have hlt : g * D < p0 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hq0pos) hbound
    exact coprime_of_le hp0 (cp_pos (a := a) hG0pos.ne') (by omega)
  obtain ⟨Einv, hEinv⟩ := exists_inv hp0q0
  obtain ⟨y, hy⟩ := exists_inv hG1L'
  obtain ⟨t1, ht1q, ht1k⟩ := Nat.chineseRemainder hL'q0.symm (t * Einv) y
  have hp0t : p0 * t1 ≡ t [MOD q0] := by
    calc p0 * t1 ≡ p0 * (t * Einv) [MOD q0] := ht1q.mul_left p0
      _ = t * (p0 * Einv) := by ring
      _ ≡ t * 1 [MOD q0] := hEinv.mul_left t
      _ = t := mul_one t
  have htk : g * D * p0 * t1 ≡ 1 [MOD L'] := (ht1k.mul_left _).trans hy
  have hp0tA : p0 * t1 ≡ t [MOD m / g] := hp0t.of_dvd Q0_dvd_A
  have hp0tL : p0 * t1 ≡ t [MOD L] := hp0t.of_dvd Q0_dvd_L
  have hp0t4a : p0 * t1 ≡ t [MOD 4 * a] := hp0t.of_dvd Q0_dvd_4a
  have ht4a : Nat.Coprime t (4 * a) := coprime_four_mul' hta
  have hp0t_cop : Nat.Coprime (p0 * t1) (4 * a) := by
    unfold Nat.Coprime; rw [hp0t4a.gcd_eq]; exact ht4a
  have ht14a : Nat.Coprime t1 (4 * a) := (Nat.coprime_mul_iff_left.mp hp0t_cop).2
  have ht12a : Nat.Coprime t1 (2 * a) :=
    Nat.Coprime.coprime_dvd_right (show 2 * a ∣ 4 * a from ⟨2, by ring⟩) ht14a
  have ht1odd : Odd t1 := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) ht12a)
  have ht1A : Nat.Coprime t1 (m / g) := by
    have : Nat.Coprime (p0 * t1) (m / g) := by
      unfold Nat.Coprime; rw [hp0tA.gcd_eq]; exact htcA
    exact (Nat.coprime_mul_iff_left.mp this).2
  have hJ1 : jacobiSym (a : ℤ) t1 = 1 := by
    have h1 : jacobiSym (a : ℤ) (p0 * t1) = jacobiSym (a : ℤ) t := jac_congr (Nat.odd_iff.mpr hp0odd |>.mul ht1odd)
      (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hta)) hp0t4a
    rw [jacobiSym.mul_right' _ hp0.ne_zero (by rintro rfl; simp at ht1odd), hJp, one_mul, hJt] at h1
    exact h1
  have hL1 : L * L' ≠ 0 := Nat.mul_ne_zero hL0 hL'pos.ne'
  have hcpG1 : coprimePart a (g * (D * p0)) = coprimePart a (g * D) * p0 := by
    rw [← mul_assoc, cp_mul hG0pos.ne' hp0.ne_zero, cp_of_coprime hp0.ne_zero
      ((Nat.Prime.coprime_iff_not_dvd hp0).mpr hp0a)]
  refine ⟨t1, ⟨Nat.mul_pos hD0 hp0.pos, ?_, ht1A, hL1, ?_, ?_, ht12a, ?_, hJ1⟩, hp0t⟩
  · have e : D * p0 * t1 = D * (p0 * t1) := by ring
    rw [e]
    calc D * (p0 * t1) ≡ D * t [MOD m / g] := hp0tA.mul_left D
      _ ≡ r / g [MOD m / g] := htA
  · rw [hcpG1]
    apply ell_dvd_iff.mpr
    apply (Nat.modEq_and_modEq_iff_modEq_mul hG0p0).mp
    refine ⟨ell_dvd_iff.mp (hLell.trans (dvd_mul_right _ _)), ?_⟩
    have : a ^ (L * L') = (a ^ L') ^ L := by rw [mul_comm, pow_mul]
    rw [this]
    simpa using hord.pow L
  · have e : g * (D * p0) * t1 = g * D * (p0 * t1) := by ring
    rw [e]
    have hcopLL' : Nat.Coprime L L' := hL'L.symm
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcopLL').mp
    refine ⟨?_, ?_⟩
    · calc g * D * (p0 * t1) ≡ g * D * t [MOD L] := hp0tL.mul_left _
        _ ≡ 1 [MOD L] := htL
    · have e2 : g * D * (p0 * t1) = g * D * p0 * t1 := by ring
      rw [e2]; exact htk
  · rw [hcpG1, ← mul_assoc, Nat.mul_div_mul_right _ _ hp0.pos]
    exact hcg

end PW2a
