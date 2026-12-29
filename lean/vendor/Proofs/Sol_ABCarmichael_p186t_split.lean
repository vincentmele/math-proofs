/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186t_split`, Prove2Me theorem 5e30b721-c7e1-5ed2-aed8-ccad4cc01c53
  https://prove2.me/theorems/5e30b721-c7e1-5ed2-aed8-ccad4cc01c53
Submission 3422446d-0057-4295-baab-367d13920332 by vincentmele,
  submitted 2026-12-23 09:07 UTC, accepted 2026-12-23 09:08 UTC.
Statement by vincentmele, published 2026-12-23 09:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:08 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186t_split`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

namespace ABCarmichael

private lemma p186t_split_phi_sqfree {a : ℕ} (ha : Squarefree a) :
    (Nat.totient a : ℝ) = ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors a
  rw [Nat.prod_primeFactors_of_squarefree ha] at h
  have ha0 : 0 < a := ha.ne_zero.bot_lt
  have h2 : Nat.totient a = ∏ p ∈ a.primeFactors, (p - 1) := by
    have : a * Nat.totient a = a * ∏ p ∈ a.primeFactors, (p - 1) := by rw [mul_comm]; exact h
    exact Nat.eq_of_mul_eq_mul_left ha0 this
  rw [h2, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).pos
  rw [Nat.cast_sub this]; simp

private lemma p186t_split_sum_inv (K : ℕ) (hK : 1 ≤ K) :
    ∑ a ∈ K.divisors.filter Squarefree, (1 : ℝ) / Nat.totient a ≤ (K : ℝ) / Nat.totient K := by
  classical
  set A := K.divisors.filter Squarefree with hA
  set g : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) with hg
  have hK0 : K ≠ 0 := by omega
  have h1 : ∀ a ∈ A, (1 : ℝ) / Nat.totient a = g a.primeFactors := by
    intro a ha
    have hsq : Squarefree a := (Finset.mem_filter.1 ha).2
    rw [p186t_split_phi_sqfree hsq, hg]
    simp only [one_div, Finset.prod_inv_distrib]
  have h2 : Set.InjOn Nat.primeFactors (A : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb']
    rw [hab]
  have h3 : ∑ a ∈ A, (1 : ℝ) / Nat.totient a = ∑ s ∈ A.image Nat.primeFactors, g s := by
    rw [Finset.sum_image h2]
    exact Finset.sum_congr rfl h1
  have hpos : ∀ p ∈ K.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have h4 : ∑ s ∈ A.image Nat.primeFactors, g s ≤ ∑ s ∈ K.primeFactors.powerset, g s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
      have hdv : a ∣ K := (Nat.mem_divisors.1 (Finset.mem_filter.1 ha).1).1
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono hdv hK0
    · intro s hs _
      rw [hg]
      refine Finset.prod_nonneg fun p hp => ?_
      have := hpos p (Finset.mem_powerset.1 hs hp)
      positivity
  have h5 : ∑ s ∈ K.primeFactors.powerset, g s
      = ∏ p ∈ K.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
  have h6 : ∏ p ∈ K.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1))
      = (∏ p ∈ K.primeFactors, (p : ℝ)) / ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have := (hpos p hp).ne'
    field_simp
    ring
  have h7 : (K : ℝ) / Nat.totient K
      = (∏ p ∈ K.primeFactors, (p : ℝ)) / ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    have h := Nat.totient_mul_prod_primeFactors K
    have hc : ((Nat.totient K : ℝ)) * ∏ p ∈ K.primeFactors, (p : ℝ)
        = (K : ℝ) * ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) h
      simp only [Nat.cast_mul, Nat.cast_prod] at this
      rw [this]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).pos]; simp
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have hphi : (0 : ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.2 hK
    have hq : (0 : ℝ) < ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := Finset.prod_pos hpos
    rw [div_eq_div_iff hphi.ne' hq.ne']
    linarith
  rw [h3, h7, ← h6, ← h5]
  exact h4

private theorem p186t_split (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (w : ℕ → ℝ) (hw0 : ∀ d, 0 ≤ w d)
    (hw : ∀ a b, 1 ≤ a → a ≤ b → w b ≤ w a) :
    ((Nat.totient K : ℝ) / K) * ∑ d ∈ (Finset.Icc 1 n).filter Squarefree, w d / Nat.totient d ≤
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Squarefree d ∧ Nat.Coprime d K),
        w d / Nat.totient d := by
  classical
  have hK0 : K ≠ 0 := by omega
  set S := (Finset.Icc 1 n).filter Squarefree with hS
  set T := (Finset.Icc 1 n).filter (fun d => Squarefree d ∧ Nat.Coprime d K) with hT
  set A := K.divisors.filter Squarefree with hA
  set F : ℕ × ℕ → ℝ := fun x => (1 : ℝ) / Nat.totient x.1 * (w x.2 / Nat.totient x.2) with hF
  set g : ℕ → ℕ × ℕ := fun d => (Nat.gcd d K, d / Nat.gcd d K) with hg
  have hdS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ n ∧ Squarefree d := by
    intro d hd
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have hmem : ∀ d ∈ S, g d ∈ A ×ˢ T := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := hdS d hd
    have hdecomp : Nat.gcd d K * (d / Nat.gcd d K) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d K)
    have hcop : Nat.Coprime (Nat.gcd d K) (d / Nat.gcd d K) := by
      have := h3
      rw [← hdecomp] at this
      exact (Nat.squarefree_mul_iff.1 this).1
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · rw [hA, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d K, hK0⟩, h3.squarefree_of_dvd (Nat.gcd_dvd_left d K)⟩
    · rw [hT, Finset.mem_filter, Finset.mem_Icc]
      have hbd : d / Nat.gcd d K ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d K)
      have hbpos : 0 < d / Nat.gcd d K := Nat.div_pos (Nat.gcd_le_left K (by omega)) (Nat.gcd_pos_of_pos_left K (by omega))
      refine ⟨⟨hbpos, (Nat.div_le_self d _).trans h2⟩, h3.squarefree_of_dvd hbd, ?_⟩
      apply Nat.coprime_of_dvd
      intro p hp hpb hpK
      have hpd : p ∣ d := hpb.trans hbd
      have hpa : p ∣ Nat.gcd d K := Nat.dvd_gcd hpd hpK
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpa hpb)
  have hle : ∀ d ∈ S, w d / Nat.totient d ≤ F (g d) := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := hdS d hd
    have hdecomp : Nat.gcd d K * (d / Nat.gcd d K) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d K)
    have hcop : Nat.Coprime (Nat.gcd d K) (d / Nat.gcd d K) := by
      have := h3
      rw [← hdecomp] at this
      exact (Nat.squarefree_mul_iff.1 this).1
    have hbpos : 0 < d / Nat.gcd d K := Nat.div_pos (Nat.gcd_le_left K (by omega)) (Nat.gcd_pos_of_pos_left K (by omega))
    have hapos : 0 < Nat.gcd d K := Nat.gcd_pos_of_pos_left K (by omega)
    have hwle : w d ≤ w (d / Nat.gcd d K) := hw _ _ hbpos (Nat.div_le_self d _)
    have hphi : (Nat.totient d : ℝ) = Nat.totient (Nat.gcd d K) * Nat.totient (d / Nat.gcd d K) := by
      conv_lhs => rw [← hdecomp]
      rw [Nat.totient_mul hcop]; push_cast; ring
    have hpa : (0 : ℝ) < Nat.totient (Nat.gcd d K) := by exact_mod_cast Nat.totient_pos.2 hapos
    have hpb : (0 : ℝ) < Nat.totient (d / Nat.gcd d K) := by exact_mod_cast Nat.totient_pos.2 hbpos
    simp only [hF, hg]
    rw [hphi, one_div, ← div_eq_inv_mul, div_div]
    rw [mul_comm (Nat.totient (d / Nat.gcd d K) : ℝ)]
    exact div_le_div_of_nonneg_right hwle (mul_pos hpa hpb).le
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro d hd e he hde
    have hdd : Nat.gcd d K * (d / Nat.gcd d K) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d K)
    have hee : Nat.gcd e K * (e / Nat.gcd e K) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e K)
    simp only [hg, Prod.mk.injEq] at hde
    calc d = Nat.gcd d K * (d / Nat.gcd d K) := hdd.symm
      _ = Nat.gcd e K * (e / Nat.gcd e K) := by rw [hde.2, hde.1]
      _ = e := hee
  have hF0 : ∀ x : ℕ × ℕ, 0 ≤ F x := by
    intro x
    simp only [hF]
    have := hw0 x.2
    positivity
  have hstep1 : ∑ d ∈ S, w d / Nat.totient d ≤ ∑ x ∈ A ×ˢ T, F x := by
    calc ∑ d ∈ S, w d / Nat.totient d ≤ ∑ d ∈ S, F (g d) := Finset.sum_le_sum hle
      _ = ∑ x ∈ S.image g, F x := (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ A ×ˢ T, F x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
          exact hmem d hd
        · intro x _ _; exact hF0 x
  have hstep2 : ∑ x ∈ A ×ˢ T, F x = (∑ a ∈ A, (1 : ℝ) / Nat.totient a) * ∑ b ∈ T, w b / Nat.totient b := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  have hinv := p186t_split_sum_inv K hK
  have hTnn : 0 ≤ ∑ b ∈ T, w b / Nat.totient b :=
    Finset.sum_nonneg fun b _ => div_nonneg (hw0 b) (Nat.cast_nonneg _)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hphi : (0 : ℝ) < Nat.totient K := by exact_mod_cast Nat.totient_pos.2 hK
  have hfin : ∑ d ∈ S, w d / Nat.totient d ≤ ((K : ℝ) / Nat.totient K) * ∑ b ∈ T, w b / Nat.totient b := by
    calc _ ≤ _ := hstep1
      _ = _ := hstep2
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv hTnn
  calc ((Nat.totient K : ℝ) / K) * ∑ d ∈ S, w d / Nat.totient d
      ≤ ((Nat.totient K : ℝ) / K) * (((K : ℝ) / Nat.totient K) * ∑ b ∈ T, w b / Nat.totient b) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = ∑ b ∈ T, w b / Nat.totient b := by
        field_simp

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186t_split (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (w : ℕ → ℝ) (hw0 : ∀ d, 0 ≤ w d)
    (hw : ∀ a b, 1 ≤ a → a ≤ b → w b ≤ w a) :
    ((Nat.totient K : ℝ) / K) * ∑ d ∈ (Finset.Icc 1 n).filter Squarefree, w d / Nat.totient d ≤
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Squarefree d ∧ Nat.Coprime d K),
        w d / Nat.totient d :=
  ABCarmichael.p186t_split K hK n w hw0 hw
