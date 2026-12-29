/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244j_powersmooth_recursion`, Prove2Me theorem 230d41fb-935b-526f-8e8e-4bb68c6f5b22
  https://prove2.me/theorems/230d41fb-935b-526f-8e8e-4bb68c6f5b22
Submission e9a31664-ecfd-4fd6-8b74-feb9e3068eab by vincentmele,
  submitted 2026-12-27 13:31 UTC, accepted 2026-12-27 13:32 UTC.
Statement by vincentmele, published 2026-12-27 13:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244j_powersmooth_recursion`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

open Real Finset

/-- `P*(d) ≤ P*(n)` for `d ∣ n ≠ 0`. -/
private lemma p244jpr_ppp_dvd (d n : ℕ) (hdn : d ∣ n) (hn : n ≠ 0) :
    primePowerPart d ≤ primePowerPart n := by
  have hd : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.1 hdn)
  unfold primePowerPart
  apply max_le_max le_rfl
  apply Finset.sup_le
  intro r hr
  have hrn : r ∈ n.primeFactors := Nat.primeFactors_mono hdn hn hr
  have hle : d.factorization r ≤ n.factorization r := (Nat.factorization_le_iff_dvd hd hn).2 hdn r
  calc r ^ d.factorization r ≤ r ^ n.factorization r :=
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos hle
    _ ≤ n.primeFactors.sup (fun p => p ^ n.factorization p) :=
        Finset.le_sup (f := fun p => p ^ n.factorization p) hrn

/-- `P*(a q) ≤ y` for a prime `q ≤ y` not dividing `a`, when `P*(a) ≤ y`. -/
private lemma p244jpr_ppp_mul (y : ℝ) (a q : ℕ) (hy : 1 ≤ y) (ha : a ≠ 0) (hq : q.Prime) (hqa : ¬ q ∣ a)
    (hqy : (q : ℝ) ≤ y) (hay : (primePowerPart a : ℝ) ≤ y) :
    (primePowerPart (a * q) : ℝ) ≤ y := by
  have hy0 : 0 ≤ y := by linarith
  have hN1 : 1 ≤ ⌊y⌋₊ := Nat.one_le_floor_iff _ |>.2 hy
  have hqN : q ≤ ⌊y⌋₊ := Nat.le_floor hqy
  have haN : primePowerPart a ≤ ⌊y⌋₊ := Nat.le_floor hay
  suffices h : primePowerPart (a * q) ≤ ⌊y⌋₊ from
    le_trans (by exact_mod_cast h) (Nat.floor_le hy0)
  unfold primePowerPart
  apply max_le hN1
  apply Finset.sup_le
  intro r hr
  rw [Nat.primeFactors_mul ha hq.ne_zero, hq.primeFactors, Finset.mem_union,
    Finset.mem_singleton] at hr
  rw [Nat.factorization_mul ha hq.ne_zero, Finsupp.add_apply]
  by_cases hrq : r = q
  · subst hrq
    rw [Nat.factorization_eq_zero_of_not_dvd hqa, hq.factorization_self]
    simpa using hqN
  · have hr' : r ∈ a.primeFactors := by tauto
    rw [hq.factorization, Finsupp.single_eq_of_ne hrq, add_zero]
    have h1 : r ^ a.factorization r ≤ a.primeFactors.sup (fun p => p ^ a.factorization p) :=
      Finset.le_sup (f := fun p => p ^ a.factorization p) hr'
    have h2 : a.primeFactors.sup (fun p => p ^ a.factorization p) ≤ primePowerPart a := by
      unfold primePowerPart; exact le_max_right _ _
    omega

/-- `ω(n) ≤ log n / log 2`, as a bound by `⌊log t / log 2⌋₊` for `n ≤ t`. -/
private lemma p244jpr_omega (t : ℝ) (n : ℕ) (hn : 1 ≤ n) (hnt : (n : ℝ) ≤ t) :
    n.primeFactors.card ≤ ⌊Real.log t / Real.log 2⌋₊ := by
  apply Nat.le_floor
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have h3 : ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ t := by
    calc ((2 ^ n.primeFactors.card : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans h2
      _ ≤ t := hnt
  have h4 := Real.log_le_log (by positivity) h3
  rw [Nat.cast_pow, Real.log_pow] at h4
  simpa using h4

/-- `B(T) = {n ≤ T : P*(n) ≤ y}`, written out. -/
private lemma p244jpr_mem (T y : ℝ) (n : ℕ) :
    n ∈ ((Finset.Icc 1 ⌊T⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y) ↔
      1 ≤ n ∧ n ≤ ⌊T⌋₊ ∧ (primePowerPart n : ℝ) ≤ y := by
  rw [Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Multiplication by a prime `q ≤ p` not dividing `a`: `B(T/p)` to the multiples of `q` in `B(T)`. -/
private lemma p244jpr_inj_mul (y T : ℝ) (p q : ℕ) (hy : 1 ≤ y) (hT : 0 ≤ T) (hp : 0 < p) (hq : q.Prime)
    (hqp : q ≤ p) (hqy : (q : ℝ) ≤ y) :
    (((Finset.Icc 1 ⌊T / p⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y).filter
        (fun a => ¬ q ∣ a)).card ≤
      (((Finset.Icc 1 ⌊T⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y).filter (fun n => q ∣ n)).card := by
  apply Finset.card_le_card_of_injOn (fun a => a * q)
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, p244jpr_mem] at ha
    obtain ⟨⟨ha1, haT, hay⟩, hqa⟩ := ha
    rw [Finset.mem_coe, Finset.mem_filter, p244jpr_mem]
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have haT' : (a : ℝ) ≤ T / p := (Nat.le_floor_iff (by positivity)).1 haT
    refine ⟨⟨?_, ?_, ?_⟩, dvd_mul_left q a⟩
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) hq.ne_zero)
    · apply Nat.le_floor
      push_cast
      have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp
      calc (a : ℝ) * q ≤ (T / p) * p :=
            mul_le_mul haT' hqp' (Nat.cast_nonneg _) (by positivity)
        _ = T := by field_simp
    · exact p244jpr_ppp_mul y a q hy (by omega) hq hqa hqy hay
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hq.pos hab

/-- Division by `p`: the multiples of `p` in `B(T)` into `B(T/p)`. -/
private lemma p244jpr_inj_div (y T : ℝ) (p : ℕ) (hp : 0 < p) :
    (((Finset.Icc 1 ⌊T⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y).filter (fun n => p ∣ n)).card ≤
      ((Finset.Icc 1 ⌊T / p⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y).card := by
  apply Finset.card_le_card_of_injOn (fun n => n / p)
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, p244jpr_mem] at hn
    obtain ⟨⟨hn1, hnT, hny⟩, hpn⟩ := hn
    rw [Finset.mem_coe, p244jpr_mem]
    have hT : 0 ≤ T := by
      rcases le_or_gt 0 T with h | h
      · exact h
      · rw [Nat.floor_of_nonpos h.le] at hnT; omega
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp, ?_, ?_⟩
    · apply Nat.le_floor
      rw [Nat.cast_div hpn (by exact_mod_cast hp.ne')]
      exact div_le_div_of_nonneg_right ((Nat.le_floor_iff hT).1 hnT) hpR.le
    · refine le_trans ?_ hny
      exact_mod_cast p244jpr_ppp_dvd (n / p) n (Nat.div_dvd_of_dvd hpn) (by omega)
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have h1 := Nat.div_mul_cancel ha.2
    have h2 := Nat.div_mul_cancel hb.2
    simp only at hab
    rw [← h1, ← h2, hab]

/-- The collision bound: `2 Ψ*(T/p, y) ≤ Ψ*(T, y)` when `π(p) ≥ 3W + 3` and `ω(n) ≤ W` on `B(T)`. -/
private lemma p244jpr_fiber (y T : ℝ) (p W : ℕ) (hy : 1 ≤ y) (hT : 0 ≤ T) (hp : p.Prime) (hpy : (p : ℝ) ≤ y)
    (hW : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ T → n.primeFactors.card ≤ W)
    (hR : 3 * W + 3 ≤ Nat.primeCounting p) :
    2 * ((Finset.Icc 1 ⌊T / p⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y).card ≤
      ((Finset.Icc 1 ⌊T⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y).card := by
  set BT := (Finset.Icc 1 ⌊T⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y with hBT
  set BTp := (Finset.Icc 1 ⌊T / p⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y with hBTp
  set R := Nat.primesLE p with hRdef
  have hRc : R.card = Nat.primeCounting p := Nat.primesLE_card_eq_primeCounting p
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hmemR : ∀ q ∈ R, q.Prime ∧ q ≤ p := by
    intro q hq
    rw [hRdef, Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range] at hq
    exact ⟨hq.2, by omega⟩
  -- ω bound on B(T/p)
  have hWp : ∀ a ∈ BTp, a.primeFactors.card ≤ W := by
    intro a ha
    rw [hBTp, p244jpr_mem] at ha
    have haT : (a : ℝ) ≤ T / p := (Nat.le_floor_iff (by positivity)).1 ha.2.1
    have hTp : T / p ≤ T := div_le_self hT (by exact_mod_cast hp.one_lt.le)
    exact hW a ha.1 (haT.trans hTp)
  -- (1) for each a, |R| ≤ #{q ∈ R : q ∤ a} + W
  have h1 : ∀ a ∈ BTp, R.card ≤ (R.filter fun q => ¬ q ∣ a).card + W := by
    intro a ha
    have ha0 : a ≠ 0 := by rw [hBTp, p244jpr_mem] at ha; omega
    have hsub : (R.filter fun q => q ∣ a) ⊆ a.primeFactors := by
      intro q hq
      rw [Finset.mem_filter] at hq
      exact Nat.mem_primeFactors.2 ⟨(hmemR q hq.1).1, hq.2, ha0⟩
    have hc := Finset.card_filter_add_card_filter_not (s := R) (fun q => q ∣ a)
    have := Finset.card_le_card hsub
    have := hWp a ha
    omega
  -- (3) for each q ∈ R, #{a ∈ BTp : q ∤ a} ≤ #{n ∈ BT : q ∣ n}
  have h3 : ∀ q ∈ R, (BTp.filter fun a => ¬ q ∣ a).card ≤ (BT.filter fun n => q ∣ n).card := by
    intro q hq
    obtain ⟨hqpr, hqp⟩ := hmemR q hq
    have hqy : (q : ℝ) ≤ y := le_trans (by exact_mod_cast hqp) hpy
    exact p244jpr_inj_mul y T p q hy hT hp.pos hqpr hqp hqy
  -- (4) ∑_{n ∈ BT} #{q ∈ R : q ∣ n} ≤ W |BT|
  have h4 : ∀ n ∈ BT, (R.filter fun q => q ∣ n).card ≤ W := by
    intro n hn
    rw [hBT, p244jpr_mem] at hn
    have hn0 : n ≠ 0 := by omega
    have hsub : (R.filter fun q => q ∣ n) ⊆ n.primeFactors := by
      intro q hq
      rw [Finset.mem_filter] at hq
      exact Nat.mem_primeFactors.2 ⟨(hmemR q hq.1).1, hq.2, hn0⟩
    exact (Finset.card_le_card hsub).trans (hW n hn.1 ((Nat.le_floor_iff hT).1 hn.2.1))
  -- double counting
  have hdc1 : ∑ a ∈ BTp, (R.filter fun q => ¬ q ∣ a).card =
      ∑ q ∈ R, (BTp.filter fun a => ¬ q ∣ a).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun a q => ¬ q ∣ a)
  have hdc2 : ∑ q ∈ R, (BT.filter fun n => q ∣ n).card =
      ∑ n ∈ BT, (R.filter fun q => q ∣ n).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun q n => q ∣ n)
  have hA : BTp.card * R.card ≤ ∑ a ∈ BTp, (R.filter fun q => ¬ q ∣ a).card + BTp.card * W := by
    calc BTp.card * R.card = ∑ a ∈ BTp, R.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ BTp, ((R.filter fun q => ¬ q ∣ a).card + W) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hB : ∑ q ∈ R, (BTp.filter fun a => ¬ q ∣ a).card ≤ W * BT.card := by
    calc ∑ q ∈ R, (BTp.filter fun a => ¬ q ∣ a).card ≤ ∑ q ∈ R, (BT.filter fun n => q ∣ n).card :=
          Finset.sum_le_sum h3
      _ = ∑ n ∈ BT, (R.filter fun q => q ∣ n).card := hdc2
      _ ≤ ∑ n ∈ BT, W := Finset.sum_le_sum h4
      _ = W * BT.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hdc1] at hA
  rw [hRc] at hA
  have hC : BTp.card * (3 * W + 3) ≤ BTp.card * Nat.primeCounting p := Nat.mul_le_mul_left _ hR
  nlinarith

private lemma p244jpr_main (y z t : ℝ) (hy : 1 ≤ y) (ht : 1 ≤ t)
    (hπ : 3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ)) :
    (1 / 2) * ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p * (PsiStar (t / p) y : ℝ) ≤
      (PsiStar t y : ℝ) * Real.log t := by
  set B := (Finset.Icc 1 ⌊t⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y with hB
  set Q := (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime with hQ
  set W := ⌊Real.log t / Real.log 2⌋₊ with hWdef
  have ht0 : 0 < t := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hΨ : (PsiStar t y : ℝ) = (B.card : ℝ) := by rw [hB]; rfl
  have hW : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ t → n.primeFactors.card ≤ W :=
    fun n hn hnt => p244jpr_omega t n hn hnt
  -- per prime: Ψ*(t/p) ≤ 2 #{n ∈ B : p ∣ n}
  have hper : ∀ p ∈ Q, (PsiStar (t / p) y : ℝ) ≤ 2 * ((B.filter fun n => p ∣ n).card : ℝ) := by
    intro p hp
    rw [hQ, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hzp, hpy⟩, hpr⟩ := hp
    have hpy' : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 hpy
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hR : 3 * W + 3 ≤ Nat.primeCounting p := by
      have h1 : Nat.primeCounting ⌊z⌋₊ ≤ Nat.primeCounting p := Nat.monotone_primeCounting hzp.le
      have h2 : (W : ℝ) ≤ Real.log t / Real.log 2 := Nat.floor_le (div_nonneg (Real.log_nonneg ht)
        (Real.log_pos (by norm_num)).le)
      have h3 : ((3 * W + 3 : ℕ) : ℝ) ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ) := by push_cast; linarith
      have h4 : 3 * W + 3 ≤ Nat.primeCounting ⌊z⌋₊ := by exact_mod_cast h3
      omega
    have htp0 : 0 ≤ t / p := by positivity
    have hWp : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ t / p → n.primeFactors.card ≤ W := by
      intro n hn hnt
      exact hW n hn (hnt.trans (div_le_self ht0.le (by exact_mod_cast hpr.one_lt.le)))
    have hfib := p244jpr_fiber y (t / p) p W hy htp0 hpr hpy' hWp hR
    have hdiv := p244jpr_inj_div y (t / p) p hpr.pos
    have hmul := p244jpr_inj_mul y t p p hy ht0.le hpr.pos hpr le_rfl hpy'
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.Icc 1 ⌊t / p⌋₊).filter fun n => (primePowerPart n : ℝ) ≤ y) (fun n => p ∣ n)
    have hnat : PsiStar (t / p) y ≤ 2 * (B.filter fun n => p ∣ n).card := by
      unfold PsiStar
      rw [hB]
      omega
    exact_mod_cast hnat
  -- ∑_{p ∈ Q} log p #{n ∈ B : p ∣ n} ≤ ∑_{n ∈ B} log n
  have hlog : ∀ n ∈ B, ∑ p ∈ Q, (if p ∣ n then Real.log p else 0) ≤ Real.log n := by
    intro n hn
    rw [hB, p244jpr_mem] at hn
    have hn0 : n ≠ 0 := by omega
    rw [← Finset.sum_filter]
    have hsub : (Q.filter fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p hp
      rw [Finset.mem_filter, hQ, Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.2 ⟨hp.1.2, hp.2, hn0⟩
    calc ∑ p ∈ Q.filter (fun p => p ∣ n), Real.log p ≤ ∑ p ∈ n.primeFactors, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      _ = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro p hp
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ Real.log n := by
          apply Real.log_le_log
          · have : 0 < ∏ p ∈ n.primeFactors, p :=
              Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
            exact_mod_cast this
          · exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hlogt : ∀ n ∈ B, Real.log n ≤ Real.log t := by
    intro n hn
    rw [hB, p244jpr_mem] at hn
    apply Real.log_le_log (by exact_mod_cast hn.1)
    exact (Nat.le_floor_iff ht0.le).1 hn.2.1
  calc (1 / 2) * ∑ p ∈ Q, Real.log p * (PsiStar (t / p) y : ℝ)
      ≤ (1 / 2) * ∑ p ∈ Q, Real.log p * (2 * ((B.filter fun n => p ∣ n).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.1 hp).2
        exact mul_le_mul_of_nonneg_left (hper p hp)
          (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
    _ = ∑ p ∈ Q, ∑ n ∈ B, (if p ∣ n then Real.log p else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        ring
    _ = ∑ n ∈ B, ∑ p ∈ Q, (if p ∣ n then Real.log p else 0) := Finset.sum_comm
    _ ≤ ∑ n ∈ B, Real.log n := Finset.sum_le_sum hlog
    _ ≤ ∑ n ∈ B, Real.log t := Finset.sum_le_sum hlogt
    _ = (PsiStar t y : ℝ) * Real.log t := by rw [Finset.sum_const, nsmul_eq_mul, hΨ]

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244j_powersmooth_recursion (y z t : ℝ) (hy : 1 ≤ y) (ht : 1 ≤ t)
    (hπ : 3 * (Real.log t / Real.log 2) + 3 ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ)) :
    (1 / 2) * ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p * (PsiStar (t / p) y : ℝ) ≤
      (PsiStar t y : ℝ) * Real.log t :=
  p244jpr_main y z t hy ht hπ
