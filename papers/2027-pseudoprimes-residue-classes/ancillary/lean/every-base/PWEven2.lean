import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1
import PWRes2
import PWRes3
import PWRes4
import Head_residues_with_character
import PWEven1
import PWT7
import PWT11

/-!
# Stage 5d (10): the reduction for the classes with `g` even, for every base (the paper, Theorem 9.1, Steps 0 and 1)

`PW2a.reduc_even` of stage 3 covers the bases `EvenCovered a` (Lemma 7.9' gives the auxiliary prime; Lemma 7.7 only for `sqf(a) ∉ {5, 15}`).
Here every base: (R★) from the Prove2Me mission's `residues_with_character` (stage 5c, with (R2)); if (R1) fails, one prime of type T7 (`exists_T7`, needs
`sqf(a) ≠ 3`, and for `sqf(a) = 3` (R1) holds automatically); if then (R2) fails (`sqf(a) ∈ {5, 15}`), one prime of type T11 (`exists_T11`).
-/

namespace PW5

/-- (R★) for the class of `t` modulo `Q`, from the Prove2Me mission's Lemma 7.7. -/
theorem rstar_of_kit {a Q t : ℕ} (ha : 1 ≤ a) (hQ4 : 4 * a ∣ Q) (hQ0 : 0 < Q) (htQ : Nat.Coprime t Q)
    (hJ : jacobiSym (a : ℤ) t = 1)
    (hR1 : 3 ∣ Q → (t ≡ 1 [MOD 3] ↔ t ≡ 1 [MOD 4]))
    (hR2 : PomeranceWagstaffBases.sqfPart a = 5 ∨ PomeranceWagstaffBases.sqfPart a = 15 →
      (t ≡ 1 [MOD 5] ↔ t ≡ 1 [MOD 4])) :
    PW.RStarChi Q (PW2a.chiA a Q hQ4 hQ0) (t : ℤ) := by
  obtain ⟨u, hu, hp⟩ := (PomeranceWagstaffBases.residues_with_character a Q t ha hQ0 hQ4 htQ hJ).1 ⟨hR1, hR2⟩
  refine ⟨_, fun i => (u i : ℤ), by split_ifs <;> norm_num, fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Int.gcd_natCast_natCast]; exact (hu i).1.1
  · have h4 := (hu i).1.2.1
    show ((u i : ℕ) : ℤ) ≡ 3 [ZMOD 4]
    unfold Int.ModEq; omega
  · intro ℓ hℓ hℓ2 hℓQ hcon
    exact (hu i).1.2.2 ℓ hℓ hℓ2 hℓQ (zmod_one_iff.mp hcon)
  · rw [Int.cast_natCast, PW2a.chiA_apply_nat hQ4 hQ0 (hu i).1.1, (hu i).2]; simp
  · have := Int.natCast_modEq_iff.mpr hp
    push_cast at this
    exact this

end PW5

namespace PW2a

lemma r1_keep11 {p t β : ℕ} (hp : p % 12 = 11) (h : p * t ≡ β [MOD 12]) (hβ3 : β % 3 ≠ 0) (hβ2 : β % 2 = 1)
    (hR : β % 3 = 1 ↔ β % 4 = 1) : t % 3 = 1 ↔ t % 4 = 1 := by
  have h12 : (p * t) % 12 = β % 12 := h
  rw [Nat.mul_mod, hp] at h12
  have ht : t % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have ey : β % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases hx : t % 12 <;> omega

lemma r2_flip11 {p t β : ℕ} (hp5 : p % 5 = 1) (hp4 : p % 4 = 3) (h5 : p * t ≡ β [MOD 5]) (h4 : p * t ≡ β [MOD 4])
    (hβ4 : β % 4 = 1 ∨ β % 4 = 3) (hn : ¬ (β % 5 = 1 ↔ β % 4 = 1)) : t % 5 = 1 ↔ t % 4 = 1 := by
  have e5 : (p * t) % 5 = β % 5 := h5
  have e4 : (p * t) % 4 = β % 4 := h4
  rw [Nat.mul_mod, hp5] at e5
  rw [Nat.mul_mod, hp4] at e4
  omega

lemma three_dvd_Q0 {a m g L L' : ℕ} (hL'3 : ¬ 3 ∣ L') (h : 3 ∣ Q0 a m g (L * L')) : 3 ∣ Q0 a m g L := by
  unfold Q0 at h ⊢
  have h1 : 3 ∣ (Nat.lcm (m / g) (L * L')) * (4 * a) := h.trans (Nat.lcm_dvd_mul _ _)
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h1 with h2 | h2
  · have h3 : 3 ∣ (m / g) * (L * L') := h2.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h4 | h4
    · exact (h4.trans (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_lcm_left _ _)
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h4 with h5 | h5
      · exact (h5.trans (Nat.dvd_lcm_right _ _)).trans (Nat.dvd_lcm_left _ _)
      · exact absurd h5 hL'3
  · exact h2.trans (Nat.dvd_lcm_right _ _)

lemma twelve_dvd_of_three {Q a : ℕ} (h3 : 3 ∣ Q) (h4 : 4 * a ∣ Q) : 12 ∣ Q :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 4) h3 ((Dvd.intro a rfl).trans h4)

set_option maxHeartbeats 1000000 in
/-- Step 0 and Step 1 of the paper, Theorem 9.1, and Lemma 7.7, for every base. -/
theorem reduc_even_gen {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m)
    (hev : Even (Nat.gcd r m)) (hIII : CondIIIstar' a r m) : ReducEven a r m := by
  have ha0 : 0 < a := by omega
  obtain ⟨u, hu0, hu2a, huc, hG1, hℓodd, hGℓ, β, hβ0, hβ2a, hβu, hβℓ, hJβ⟩ := hIII hev
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hgm := Nat.gcd_dvd_right r m
  have hgr := Nat.gcd_dvd_left r m
  have hrA : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  generalize hgdef : Nat.gcd r m = g at *
  have hG0pos : 0 < g * u := Nat.mul_pos hg0 hu0
  have hcpne : coprimePart a (g * u) ≠ 0 := (cp_pos hG0pos.ne').ne'
  have hcpc : Nat.Coprime a (coprimePart a (g * u)) := (cp_dvd_self hG0pos.ne').2.symm
  have hℓ0 : ell a (coprimePart a (g * u)) ≠ 0 := ell_ne_zero hcpne hcpc
  have hcg0 : (g * u) / coprimePart a (g * u) ∣ a := (condG_iff hG0pos.ne' ha0.ne').mpr hG1
  have hAm : g * (m / g) = m := Nat.mul_div_cancel' hgm
  have hA0 : m / g ≠ 0 := by intro h; rw [h] at hAm; omega
  have hβA : Nat.Coprime β (m / g) := by
    have : Nat.Coprime (β * u) (m / g) := by
      unfold Nat.Coprime; rw [hβu.gcd_eq]; exact hrA
    exact (Nat.coprime_mul_iff_left.mp this).1
  generalize hℓdef : ell a (coprimePart a (g * u)) = ℓ0 at *
  have hS0 : EvS a r m g u β ℓ0 :=
    ⟨hu0, by simpa [mul_comm] using hβu, hβA, hℓ0, by rw [hℓdef], by simpa [mul_comm] using hβℓ, hβ2a, hcg0, hJβ⟩
  -- the last step: (R★) and the packaging
  have fin : ∀ D t L, EvS a r m g D t L → (3 ∣ Q0 a m g L → (t ≡ 1 [MOD 3] ↔ t ≡ 1 [MOD 4])) →
      (PomeranceWagstaffBases.sqfPart a = 5 ∨ PomeranceWagstaffBases.sqfPart a = 15 →
        (t ≡ 1 [MOD 5] ↔ t ≡ 1 [MOD 4])) → ReducEven a r m := by
    intro D t L hS hR1 hR2
    obtain ⟨hD0, htA, htcA, hL0, hLell, htL, hta, hcg, hJt⟩ := hS
    have hQ0 := Q0_pos ha0 hA0 hL0
    have htL' : Nat.Coprime t L := (coprime_of_mul_modEq_one htL).2
    have htQ : Nat.Coprime t (Q0 a m g L) := coprime_lcm (coprime_lcm htcA htL') (coprime_four_mul' hta)
    have hR := PW5.rstar_of_kit (by omega) Q0_dvd_4a hQ0 htQ hJt hR1 hR2
    exact reduc_pack ha hm hgdef hD0 hev htA htcA hL0 hLell htL hta hcg rfl Q0_dvd_4a hQ0 hR
  -- phase 1: (R1)
  have phase1 : ∃ D t L, EvS a r m g D t L ∧ (3 ∣ Q0 a m g L → (t ≡ 1 [MOD 3] ↔ t ≡ 1 [MOD 4])) := by
    by_cases hR1 : 3 ∣ Q0 a m g ℓ0 → (β ≡ 1 [MOD 3] ↔ β ≡ 1 [MOD 4])
    · exact ⟨u, β, ℓ0, hS0, hR1⟩
    · obtain ⟨h3Q, hnR1⟩ := Classical.not_imp.mp hR1
      have hs3 : PomeranceWagstaffBases.sqfPart a ≠ 3 := by
        intro hs3
        obtain ⟨b, hb0, hab⟩ := PW5.sqf_decomp (by omega : 1 ≤ a)
        rw [hs3] at hab
        apply hnR1
        have := r1_of_three hab hβ2a hJβ
        unfold Nat.ModEq; omega
      have hQpos := Q0_pos ha0 hA0 hℓ0
      have hBpos : 0 < Q0 a m g ℓ0 * (g * u) := Nat.mul_pos hQpos hG0pos
      have haB : a ∣ Q0 a m g ℓ0 * (g * u) :=
        ((Dvd.intro_left 4 rfl : a ∣ 4 * a).trans Q0_dvd_4a).trans (Dvd.intro _ rfl)
      obtain ⟨p0, L', hp0, hbd, hp12, hpa, hJp, hL'pos, hL'lt, hL'odd, hL'3, hL'cop, hord⟩ :=
        PW5.exists_T7 ha hs3 hBpos haB
      have hp0odd : p0 % 2 = 1 := by omega
      obtain ⟨t1, hS1, hp0t⟩ := ev_step ha hm hg0 hgm hS0 hp0 hpa hp0odd hJp (by omega) hL'pos hL'lt hL'cop hord
      refine ⟨u * p0, t1, ℓ0 * L', hS1, fun _ => ?_⟩
      have h12 : 12 ∣ Q0 a m g ℓ0 := twelve_dvd_of_three h3Q Q0_dvd_4a
      have hp0t12 : p0 * t1 ≡ β [MOD 12] := hp0t.of_dvd h12
      have hβQ : Nat.Coprime β (Q0 a m g ℓ0) := by
        have hβL : Nat.Coprime β ℓ0 := (coprime_of_mul_modEq_one hβℓ).1
        exact coprime_lcm (coprime_lcm hβA hβL) (coprime_four_mul' hβ2a)
      have hβ3 : β % 3 ≠ 0 := by
        intro h
        have : 3 ∣ Nat.gcd β (Q0 a m g ℓ0) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) h3Q
        rw [hβQ] at this; omega
      have hβ2 : β % 2 = 1 := Nat.odd_iff.mp
        (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hβ2a))
      have hn : ¬ (β % 3 = 1 ↔ β % 4 = 1) := by
        intro h; apply hnR1; unfold Nat.ModEq; omega
      have := r1_flip (Or.inr hp12) hp0t12 hβ3 hβ2 hn
      unfold Nat.ModEq; omega
  obtain ⟨D, t, L, hS, hR1⟩ := phase1
  -- phase 2: (R2)
  by_cases hR2 : PomeranceWagstaffBases.sqfPart a = 5 ∨ PomeranceWagstaffBases.sqfPart a = 15 →
      (t ≡ 1 [MOD 5] ↔ t ≡ 1 [MOD 4])
  · exact fin D t L hS hR1 hR2
  · obtain ⟨hs, hnR2⟩ := Classical.not_imp.mp hR2
    obtain ⟨hD0, htA, htcA, hL0, hLell, htL, hta, hcg, hJt⟩ := hS
    have hS' : EvS a r m g D t L := ⟨hD0, htA, htcA, hL0, hLell, htL, hta, hcg, hJt⟩
    have hQpos := Q0_pos ha0 hA0 hL0
    have hDpos := hD0
    have hBpos : 0 < Q0 a m g L * (g * D) := Nat.mul_pos hQpos (Nat.mul_pos hg0 hDpos)
    have haB : a ∣ Q0 a m g L * (g * D) :=
      ((Dvd.intro_left 4 rfl : a ∣ 4 * a).trans Q0_dvd_4a).trans (Dvd.intro _ rfl)
    obtain ⟨p0, L', hp0, hbd, hp12, hp5, hpa, hJp, hL'pos, hL'lt, hL'odd, hL'3, hL'cop, hord⟩ :=
      PW5.exists_T11 ha hs hBpos haB
    have hp0odd : p0 % 2 = 1 := by omega
    obtain ⟨t1, hS1, hp0t⟩ := ev_step ha hm hg0 hgm hS' hp0 hpa hp0odd hJp (by omega) hL'pos hL'lt hL'cop hord
    have h5a : 5 ∣ a := by
      obtain ⟨b, hb0, hab⟩ := PW5.sqf_decomp (by omega : 1 ≤ a)
      rw [hab]
      rcases hs with hs | hs <;> rw [hs]
      · exact Dvd.dvd.mul_right (dvd_refl 5) _
      · exact Dvd.dvd.mul_right (by norm_num) _
    have h5Q : 5 ∣ Q0 a m g L := (h5a.trans (Dvd.intro_left 4 rfl)).trans Q0_dvd_4a
    have h4Q : 4 ∣ Q0 a m g L := (Dvd.intro a rfl).trans Q0_dvd_4a
    have htQ : Nat.Coprime t (Q0 a m g L) :=
      coprime_lcm (coprime_lcm htcA (coprime_of_mul_modEq_one htL).2) (coprime_four_mul' hta)
    have ht2 : t % 2 = 1 := Nat.odd_iff.mp
      (Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hta))
    refine fin (D * p0) t1 (L * L') hS1 ?_ ?_
    · intro h3Q'
      have h3Q := three_dvd_Q0 hL'3 h3Q'
      have h12 : 12 ∣ Q0 a m g L := twelve_dvd_of_three h3Q Q0_dvd_4a
      have ht3 : t % 3 ≠ 0 := by
        intro h
        have : 3 ∣ Nat.gcd t (Q0 a m g L) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) h3Q
        rw [htQ] at this; omega
      have hR1' := hR1 h3Q
      have := r1_keep11 hp12 (hp0t.of_dvd h12) ht3 ht2 (by unfold Nat.ModEq at hR1'; omega)
      unfold Nat.ModEq; omega
    · intro _
      have hp4 : p0 % 4 = 3 := by omega
      have := r2_flip11 hp5 hp4 (hp0t.of_dvd h5Q) (hp0t.of_dvd h4Q) (by omega)
        (by intro h; apply hnR2; unfold Nat.ModEq; omega)
      unfold Nat.ModEq; omega

end PW2a
