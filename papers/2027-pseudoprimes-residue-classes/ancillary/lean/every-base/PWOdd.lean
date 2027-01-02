import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWAux2

/-!
# Stage 5d (3): Theorem 1.7 of the paper (classes with `g` odd) for every base

The reduction `PW2a.reduc` (stage 2a, Steps 0 and 1 of Theorems 8.1 and 8.2) and the deduction of Theorem 1.7 from the core
theorem, repeated from `PWExist2aParts/D4_reduc.lean` and `D5_theorem.lean` with the hypothesis `OddCovered a` removed: the only use
of it was the auxiliary primes, now `PW5.aux_primes_gen` (every base, from `power_residue_primes`).
-/

namespace PW2a

lemma reduc_gen {a r m : ℕ} (ha : 2 ≤ a) (hm : 0 < m) (hodd : Odd (Nat.gcd r m))
    (hH : CondH a r m) (hG : CondG a r m) : Reduc a r m := by
  obtain ⟨α, hα1, hα2, hαA, hαℓ⟩ := exists_alpha hm hH
  have hg0 : 0 < Nat.gcd r m := Nat.gcd_pos_of_pos_right r hm
  have hgm : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
  have hgr : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
  have hrA : Nat.Coprime (r / Nat.gcd r m) (m / Nat.gcd r m) := Nat.coprime_div_gcd_div_gcd hg0
  have hcpne : coprimePart a (Nat.gcd r m) ≠ 0 := (cp_pos hg0.ne').ne'
  have hcpc : Nat.Coprime a (coprimePart a (Nat.gcd r m)) := (cp_dvd_self hg0.ne').2.symm
  have hℓ0 : ell a (coprimePart a (Nat.gcd r m)) ≠ 0 := ell_ne_zero hcpne hcpc
  unfold CondG at hG
  generalize hℓ : ell a (coprimePart a (Nat.gcd r m)) = ℓ at *
  clear hH
  generalize hg : Nat.gcd r m = g at *
  have hAm : g * (m / g) = m := Nat.mul_div_cancel' hgm
  have hA0 : m / g ≠ 0 := by intro h; rw [h] at hAm; omega
  set A := m / g with hA
  set q := Nat.lcm A ℓ with hq
  have hq0 : q ≠ 0 := Nat.lcm_ne_zero hA0 hℓ0
  have hAq : A ∣ q := Nat.dvd_lcm_left _ _
  have hℓq : ℓ ∣ q := Nat.dvd_lcm_right _ _
  have hαq : Nat.Coprime α q := coprime_lcm hαA hαℓ
  by_cases hcaseA : ∃ t, t ≡ α [MOD q] ∧ (t % 12 = 1 ∨ t % 12 = 11)
  · obtain ⟨t, htα, ht12⟩ := hcaseA
    refine ⟨m, r, g, t, Nat.pos_of_ne_zero (by omega), dvd_rfl, Nat.ModEq.refl _, hg0, hodd, hgm, hgr,
      ?_, ?_, ?_, ht12, hG⟩
    · exact (htα.of_dvd hAq).trans hα1
    · have : t ≡ α [MOD A] := htα.of_dvd hAq
      unfold Nat.Coprime; rw [this.gcd_eq]; exact hαA
    · rw [hℓ]; exact (((htα.of_dvd hℓq).mul_left g)).trans hα2
  · obtain ⟨h12q, hα12⟩ := pm12_of_not α q hq0 hαq hcaseA
    have hW : 0 < m * g * ℓ := Nat.mul_pos (Nat.mul_pos hm hg0) (Nat.pos_of_ne_zero hℓ0)
    obtain ⟨D, L, hD0, hDodd, hD12, hDa, hDW, hL0, hLodd, hLW, hDL, hDord⟩ :=
      PW5.aux_primes_gen ha hW (α12 := α % 12) hα12
    have hAW : A ∣ m * g * ℓ := (Nat.div_dvd_of_dvd hgm).trans ⟨g * ℓ, by ring⟩
    have hℓW : ℓ ∣ m * g * ℓ := ⟨m * g, by ring⟩
    have hgW : g ∣ m * g * ℓ := ⟨m * ℓ, by ring⟩
    have hDA : Nat.Coprime D A := (hDW A hAW).symm
    have hDℓ : Nat.Coprime D ℓ := (hDW ℓ hℓW).symm
    have hDg : Nat.Coprime D g := (hDW g hgW).symm
    have hDq : Nat.Coprime D q := coprime_lcm hDA hDℓ
    obtain ⟨Einv, hEinv⟩ := exists_inv hDq
    have hLA : Nat.Coprime A L := hLW A hAW
    have hLℓ : Nat.Coprime ℓ L := hLW ℓ hℓW
    have hLg : Nat.Coprime g L := hLW g hgW
    have hqL : Nat.Coprime q L := (coprime_lcm hLA.symm hLℓ.symm).symm
    have hgD : Nat.Coprime (g * D) L := Nat.Coprime.mul_left hLg hDL
    obtain ⟨t2, ht2⟩ := exists_inv hgD
    obtain ⟨tt, htt1, htt2⟩ := Nat.chineseRemainder hqL (α * Einv) t2
    have hq1 : D * tt ≡ α [MOD q] := by
      calc D * tt ≡ D * (α * Einv) [MOD q] := htt1.mul_left D
        _ = α * (D * Einv) := by ring
        _ ≡ α * 1 [MOD q] := hEinv.mul_left α
        _ = α := mul_one α
    have hqA : D * tt ≡ r / g [MOD A] := (hq1.of_dvd hAq).trans hα1
    have hqℓ : g * (D * tt) ≡ 1 [MOD ℓ] := ((hq1.of_dvd hℓq).mul_left g).trans hα2
    have hL1 : (g * D) * tt ≡ 1 [MOD L] := (htt2.mul_left (g * D)).trans ht2
    have htt12 : tt % 12 = 1 := by
      have h12 : D * tt ≡ α [MOD 12] := hq1.of_dvd h12q
      have hDα : D ≡ α [MOD 12] := by unfold Nat.ModEq; omega
      have h1 : α * tt ≡ α * 1 [MOD 12] := by
        calc α * tt ≡ D * tt [MOD 12] := hDα.symm.mul_right tt
          _ ≡ α [MOD 12] := h12
          _ = α * 1 := (mul_one α).symm
      have hcop12 : Nat.gcd 12 α = 1 := by
        rw [Nat.gcd_rec]
        rcases hα12 with h | h <;> rw [h] <;> norm_num
      have := Nat.ModEq.cancel_left_of_coprime hcop12 h1
      unfold Nat.ModEq at this
      omega
    have hM : m * D / (g * D) = A := Nat.mul_div_mul_right m g hD0
    have hR : g * D * tt / (g * D) = tt := Nat.mul_div_cancel_left tt (Nat.mul_pos hg0 hD0)
    have hZ1 : 1 ≤ g * D * tt := by
      have : tt ≠ 0 := by rintro rfl; simp at htt12
      exact Nat.mul_pos (Nat.mul_pos hg0 hD0) (Nat.pos_of_ne_zero this)
    have hZodd : Odd (g * D * tt) := (hodd.mul hDodd).mul (Nat.odd_iff.mpr (by omega))
    have hcpD : coprimePart a (g * D) = coprimePart a g * D := by
      rw [cp_mul hg0.ne' hD0.ne', cp_of_coprime hD0.ne' hDa]
    refine ⟨m * D, g * D * tt, g * D, tt, Nat.mul_pos hm hD0, dvd_mul_right _ _, ?_, Nat.mul_pos hg0 hD0,
      hodd.mul hDodd, mul_dvd_mul_right hgm D, dvd_mul_right _ _, ?_, ?_, ?_, Or.inl htt12, ?_⟩
    · have h3 := hqA.mul_left' g
      rw [hAm, Nat.mul_div_cancel' hgr] at h3
      calc g * D * tt = g * (D * tt) := by ring
        _ ≡ r [MOD m] := h3
    · rw [hM, hR]
    · rw [hM]
      have h1 : Nat.Coprime (D * tt) A := by
        unfold Nat.Coprime; rw [hqA.gcd_eq]; exact hrA
      exact (Nat.coprime_mul_iff_left.mp h1).2
    · rw [hcpD]
      apply ((Nat.modEq_iff_dvd' hZ1).mpr ?_).symm
      apply ell_dvd_iff.mpr
      have hcopcpD : Nat.Coprime (coprimePart a g) D :=
        Nat.Coprime.coprime_dvd_left (cp_dvd_self (a := a) hg0.ne').1 hDg.symm
      apply (Nat.modEq_and_modEq_iff_modEq_mul hcopcpD).mp
      refine ⟨?_, ?_⟩
      · have hℓZ : ℓ ∣ g * D * tt - 1 :=
          (Nat.modEq_iff_dvd' hZ1).mp (by rw [mul_assoc]; exact hqℓ.symm)
        rw [← hℓ] at hℓZ
        exact ell_dvd_iff.mp hℓZ
      · exact hDord _ hZ1 hZodd ((Nat.modEq_iff_dvd' hZ1).mp hL1.symm)
    · rw [hcpD, Nat.mul_div_mul_right g _ hD0]
      exact hG


theorem theorem17_gen_of (h74 : PW.Prop74Odd) (h78 : PW.Lemma78Trivial) (h94 : Res94) :
    ∀ a r m : ℕ, 2 ≤ a → 0 < m → ¬ Even (Nat.gcd r m) → CondH a r m → CondG a r m →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n}.ncard : ℝ) := by
  intro a r m ha hm hodd hH hG ε hε
  have hodd' : Odd (Nat.gcd r m) := Nat.not_even_iff_odd.mp hodd
  obtain ⟨M, R, G, t, hM, hmM, hRr, hG0, hGodd, hGM, hGR, ht, htc, htl, ht12, hcg⟩ :=
    reduc_gen ha hm hodd' hH hG
  obtain ⟨x₀, hx₀⟩ := core h74 h78 h94 ha hM hG0 hGodd hGM hGR ht htc htl ht12 hcg ε hε
  refine ⟨x₀, fun x hx => ?_⟩
  refine lt_of_lt_of_le (hx₀ x hx) ?_
  set T : Set ℕ := {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ r [MOD m] ∧ Odd n ∧ IsPseudoprime a n} with hT
  have hfin : T.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.1)
  have hsub : {n : ℕ | (n : ℝ) ≤ x ∧ n ≡ R [MOD M] ∧ Odd n ∧ IsPseudoprime a n} ⊆ T := by
    rintro n ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ((h2.of_dvd hmM).trans hRr), h3, h4⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin


end PW2a
