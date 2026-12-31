/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246j_sieve`, Prove2Me theorem cd2121bc-a3fb-51da-ba7d-477dad5251c1
  https://prove2.me/theorems/cd2121bc-a3fb-51da-ba7d-477dad5251c1
Submission b746cfeb-aec2-440e-871a-3a3ad65cc46a by vincentmele,
  submitted 2026-12-30 18:07 UTC, accepted 2026-12-30 18:09 UTC.
Statement by vincentmele, published 2026-12-30 18:03 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 18:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sieve`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_phi_facts

open LarsenShiftedCarmichael

namespace SQ1Sv

private lemma cop_mod (m n : ℕ) : Nat.Coprime (m % n) n ↔ Nat.Coprime m n := by
  unfold Nat.Coprime; rw [← Nat.gcd_rec n m, Nat.gcd_comm]

private lemma coprime_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : Nat.Coprime b n) : Nat.Coprime a n := by
  rw [← cop_mod, h, cop_mod]; exact hb

/-- The class `≡ c (W)`, `≡ -1 (q/W)` modulo `q`, and `1` for other `q`. -/
private noncomputable def jcls (W c : ℕ) (q : ℕ) : ℕ :=
  if h : W ∣ q ∧ Nat.Coprime W (q / W) ∧ 0 < q then (Nat.chineseRemainder h.2.1 c (q / W - 1) : ℕ) else 1

private lemma jcls_coprime (W c : ℕ) (hW : 0 < W) (hc : Nat.Coprime c W) (q : ℕ) :
    Nat.Coprime (jcls W c q) q := by
  unfold jcls
  split_ifs with h
  · set k := (Nat.chineseRemainder h.2.1 c (q / W - 1) : ℕ)
    have hk1 : k ≡ c [MOD W] := (Nat.chineseRemainder h.2.1 c (q / W - 1)).2.1
    have hk2 : k ≡ q / W - 1 [MOD q / W] := (Nat.chineseRemainder h.2.1 c (q / W - 1)).2.2
    have hq : q = W * (q / W) := (Nat.mul_div_cancel' h.1).symm
    have hm : 1 ≤ q / W := Nat.div_pos (Nat.le_of_dvd h.2.2 h.1) hW
    have hcop : Nat.Coprime (q / W - 1) (q / W) :=
      (Nat.coprime_self_sub_left hm).mpr (Nat.coprime_one_left _)
    rw [hq]
    exact Nat.Coprime.mul_right (coprime_of_modEq hk1 hc) (coprime_of_modEq hk2 hcop)
  · exact Nat.coprime_one_left q

private lemma jcls_spec (W c d : ℕ) (hW : 0 < W) (hd : 0 < d) (hdW : Nat.Coprime d W) :
    jcls W c (d * W) ≡ c [MOD W] ∧ d ∣ jcls W c (d * W) + 1 := by
  have hdiv : d * W / W = d := Nat.mul_div_cancel d hW
  have h : W ∣ d * W ∧ Nat.Coprime W (d * W / W) ∧ 0 < d * W :=
    ⟨Dvd.intro_left d rfl, by rw [hdiv]; exact hdW.symm, Nat.mul_pos hd hW⟩
  unfold jcls
  rw [dif_pos h]
  have h1 := (Nat.chineseRemainder h.2.1 c (d * W / W - 1)).2.1
  have h2 := (Nat.chineseRemainder h.2.1 c (d * W / W - 1)).2.2
  generalize (Nat.chineseRemainder h.2.1 c (d * W / W - 1) : ℕ) = K at h1 h2 ⊢
  rw [hdiv] at h2
  refine ⟨h1, ?_⟩
  have h3 : K + 1 ≡ d - 1 + 1 [MOD d] := Nat.ModEq.add_right 1 h2
  rw [Nat.sub_add_cancel hd] at h3
  exact (Nat.modEq_zero_iff_dvd).mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

end SQ1Sv

open SQ1Sv in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246j_sieve (v : ℤ) (W c : ℕ) (hW : 0 < W) (hW2 : 2 ∣ W) (hc : Nat.Coprime c W) (x z : ℝ) :
    ∃ (S : BoundingSieve) (j : ℕ → ℕ),
      (∀ p ∈ S.prodPrimes.primeFactors, ¬ p ∣ W ∧ jacobiSym v p = -1 ∧ (p : ℝ) < z) ∧
      (∀ p ∈ S.prodPrimes.primeFactors, S.nu p = 1 / ((p : ℝ) - 1)) ∧
      S.totalMass = (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient W : ℝ) ∧
      (∀ q : ℕ, Nat.Coprime (j q) q) ∧
      (∀ d ∈ S.prodPrimes.divisors, |S.rem d| =
        |((((Finset.range (⌊x⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ p ≡ j (d * W) [MOD d * W])).card : ℕ) : ℝ) -
          (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient (d * W) : ℝ)|) ∧
      S.siftedSum = ({p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ c [MOD W] ∧
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (p + 1) / 2 → ¬ ℓ ∣ W → jacobiSym v ℓ = -1 → z ≤ (ℓ : ℝ)}.ncard : ℝ) := by
  classical
  -- the sifting primes
  set I : Finset ℕ := (Finset.range ⌈z⌉₊).filter
    (fun ℓ => ℓ.Prime ∧ ¬ ℓ ∣ W ∧ jacobiSym v ℓ = -1 ∧ (ℓ : ℝ) < z) with hI
  have hIp : ∀ ℓ ∈ I, ℓ.Prime ∧ ¬ ℓ ∣ W ∧ jacobiSym v ℓ = -1 ∧ (ℓ : ℝ) < z := by
    intro ℓ hℓ; exact (Finset.mem_filter.mp hℓ).2
  have hI3 : ∀ ℓ ∈ I, 3 ≤ ℓ := by
    intro ℓ hℓ
    obtain ⟨hp, hW', -⟩ := hIp ℓ hℓ
    have : ℓ ≠ 2 := by rintro rfl; exact hW' hW2
    have := hp.two_le; omega
  set P : ℕ := ∏ ℓ ∈ I, ℓ with hP
  have hPsq : Squarefree P := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hIp p hp).1.squarefree)
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hIp p hp).1 (hIp q hq).1).mpr hpq
  have hPpf : P.primeFactors = I := by
    have := Nat.primeFactors_prod (s := I) (fun p hp => (hIp p hp).1)
    simpa [hP] using this
  have hP0 : P ≠ 0 := hPsq.ne_zero
  have hdvdI : ∀ p : ℕ, p.Prime → p ∣ P → p ∈ I := by
    intro p hp hpP
    rw [← hPpf]; exact Nat.mem_primeFactors.mpr ⟨hp, hpP, hP0⟩
  have hPW : Nat.Coprime P W := by
    apply Nat.Coprime.prod_left
    intro ℓ hℓ
    exact (Nat.Prime.coprime_iff_not_dvd (hIp ℓ hℓ).1).mpr (hIp ℓ hℓ).2.1
  have hP2 : Nat.Coprime P 2 := Nat.Coprime.coprime_dvd_right hW2 hPW
  -- the primes p
  set A : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ c [MOD W]) with hA
  have hcodd : c % 2 = 1 := by
    have : Nat.Coprime c 2 := Nat.Coprime.coprime_dvd_right hW2 hc
    exact Nat.odd_iff.mp (Nat.coprime_two_right.mp this)
  have hAodd : ∀ p ∈ A, p % 2 = 1 ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨-, hpp, hpc⟩ := Finset.mem_filter.mp hp
    have h2 : p % 2 = c % 2 := Nat.ModEq.of_dvd hW2 hpc
    have := hpp.two_le
    refine ⟨by omega, ?_⟩
    by_contra h; have : p = 2 := by omega
    rw [this] at h2; omega
  have hinj : Set.InjOn (fun p => (p + 1) / 2) (A : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hAodd a ha
    have h2 := hAodd b hb
    simp only at hab
    omega
  have hcardf : ∀ (f : ℕ → Prop) [DecidablePred f],
      ((A.image (fun p => (p + 1) / 2)).filter f).card = (A.filter (fun p => f ((p + 1) / 2))).card := by
    intro f _
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    exact hinj.mono (by intro a ha; exact (Finset.mem_filter.mp ha).1)
  set g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) with hg
  set Li : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t with hLi
  let S : BoundingSieve :=
    { support := A.image (fun p => (p + 1) / 2)
      prodPrimes := P
      prodPrimes_squarefree := hPsq
      weights := fun _ => 1
      weights_nonneg := fun _ => by norm_num
      totalMass := Li / (Nat.totient W : ℝ)
      nu := ArithmeticFunction.prodPrimeFactors g
      nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors g
      nu_pos_of_prime := fun p hp _ => by
        rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
          Finset.prod_singleton]
        have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        show (0 : ℝ) < 1 / ((p : ℝ) - 1)
        apply one_div_pos.mpr; linarith
      nu_lt_one_of_prime := fun p hp hpP => by
        rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
          Finset.prod_singleton]
        have : (3 : ℝ) ≤ p := by exact_mod_cast hI3 p (hdvdI p hp hpP)
        show 1 / ((p : ℝ) - 1) < 1
        rw [div_lt_one (by linarith)]; linarith }
  have hnu_prime : ∀ p : ℕ, p.Prime → S.nu p = g p := by
    intro p hp
    show ArithmeticFunction.prodPrimeFactors g p = g p
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
  have hnu_e : ∀ e : ℕ, e ∣ P → S.nu e = 1 / (Nat.totient e : ℝ) := by
    intro e he
    have hesq : Squarefree e := Squarefree.squarefree_of_dvd he hPsq
    have hpf : ∀ p ∈ e.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have h1 : S.nu e = ∏ p ∈ e.primeFactors, S.nu p := (S.prod_primeFactors_nu he).symm
    have h2 := p246g_l2_phi_facts.2 1 one_pos e.primeFactors hpf
    rw [Nat.prod_primeFactors_of_squarefree hesq] at h2
    simp only [one_mul, Nat.totient_one, Nat.cast_one, div_one] at h2
    rw [h1, h2]
    have : ∏ p ∈ e.primeFactors, S.nu p = ∏ p ∈ e.primeFactors, (1 / (Nat.totient p : ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hnu_prime p (hpf p hp), hg]
      have hpp := hpf p hp
      rw [Nat.totient_prime hpp]
      have : (1 : ℕ) ≤ p := hpp.one_lt.le
      push_cast [Nat.cast_sub this]
      rfl
    rw [this, Finset.prod_div_distrib]
    simp
  refine ⟨S, jcls W c, ?_, ?_, rfl, jcls_coprime W c hW hc, ?_, ?_⟩
  · intro p hp
    have hpI : p ∈ I := by rw [← hPpf]; exact hp
    exact ⟨(hIp p hpI).2.1, (hIp p hpI).2.2.1, (hIp p hpI).2.2.2⟩
  · intro p hp
    exact hnu_prime p (Nat.prime_of_mem_primeFactors hp)
  · intro d hd
    have hdP : d ∣ P := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdW : Nat.Coprime d W := Nat.Coprime.coprime_dvd_left hdP hPW
    have hd2 : Nat.Coprime d 2 := Nat.Coprime.coprime_dvd_left hdP hP2
    obtain ⟨hj1, hj2⟩ := jcls_spec W c d hW hd0 hdW
    set k := jcls W c (d * W) with hk
    -- the multiple count: d ∣ (p + 1)/2 iff p ≡ -1 (mod d)
    have hiff : ∀ p ∈ A, (d ∣ (p + 1) / 2 ↔ p ≡ k [MOD d * W]) := by
      intro p hp
      obtain ⟨-, -, hpc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpo, hp3⟩ := hAodd p hp
      have hp1 : p + 1 = 2 * ((p + 1) / 2) := by omega
      have hk0 : k + 1 ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hj2
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hdW]
      constructor
      · intro h
        refine ⟨?_, hpc.trans hj1.symm⟩
        have h1 : p + 1 ≡ 0 [MOD d] := by
          apply Nat.modEq_zero_iff_dvd.mpr
          rw [hp1]; exact Dvd.dvd.mul_left h 2
        exact Nat.ModEq.add_right_cancel' 1 (h1.trans hk0.symm)
      · rintro ⟨h1, -⟩
        have h2 : p + 1 ≡ 0 [MOD d] := (Nat.ModEq.add_right 1 h1).trans hk0
        have h3 : d ∣ p + 1 := Nat.modEq_zero_iff_dvd.mp h2
        rw [hp1] at h3
        exact (Nat.Coprime.dvd_of_dvd_mul_left hd2 h3)
    have hmult : S.multSum d = (((Finset.range (⌊x⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ p ≡ k [MOD d * W])).card : ℝ) := by
      show ∑ n ∈ A.image (fun p => (p + 1) / 2), (if d ∣ n then (1 : ℝ) else 0) = _
      rw [Finset.sum_boole, hcardf (fun n => d ∣ n)]
      congr 2
      ext p
      simp only [hA, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hpx, hpp, hpc⟩, hd'⟩
        have hpA : p ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpx, hpp, hpc⟩
        exact ⟨hpx, hpp, (hiff p hpA).mp hd'⟩
      · rintro ⟨hpx, hpp, hpk⟩
        have hpc : p ≡ c [MOD W] := (Nat.ModEq.of_mul_left d hpk).trans hj1
        have hpA : p ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpx, hpp, hpc⟩
        exact ⟨⟨hpx, hpp, hpc⟩, (hiff p hpA).mpr hpk⟩
    have hrem : S.rem d = (((Finset.range (⌊x⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ p ≡ k [MOD d * W])).card : ℝ) - Li / (Nat.totient (d * W) : ℝ) := by
      rw [BoundingSieve.rem, hmult, hnu_e d hdP, Nat.totient_mul hdW]
      show _ - 1 / (Nat.totient d : ℝ) * (Li / (Nat.totient W : ℝ)) = _
      push_cast
      ring
    rw [hrem]
  · show (∑ n ∈ A.image (fun p => (p + 1) / 2), if Nat.Coprime P n then (1 : ℝ) else 0) = _
    rw [Finset.sum_boole, hcardf (fun n => Nat.Coprime P n)]
    rw [← Set.ncard_coe_finset]
    congr 2
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, hA, Finset.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hpx, hpp, hpc⟩, hcop⟩
      refine ⟨hpp, ?_, hpc, ?_⟩
      · have : p ≤ ⌊x⌋₊ := by omega
        have h2 : 2 ≤ ⌊x⌋₊ := le_trans hpp.two_le this
        have hx0 : 0 ≤ x := by
          by_contra hneg; push_neg at hneg
          rw [Nat.floor_of_nonpos hneg.le] at h2; omega
        exact (Nat.le_floor_iff hx0).mp this
      · intro ℓ hℓ hℓn hℓW hℓJ
        by_contra hlt; push_neg at hlt
        have hℓI : ℓ ∈ I := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hℓ, hℓW, hℓJ, hlt⟩
        have h1 : ℓ ∣ P := Finset.dvd_prod_of_mem (fun q => q) hℓI
        have := Nat.dvd_gcd h1 hℓn
        rw [Nat.Coprime.gcd_eq_one hcop] at this
        exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
    · rintro ⟨hpp, hpx, hpc, hsift⟩
      refine ⟨⟨by have := Nat.le_floor hpx; omega, hpp, hpc⟩, ?_⟩
      apply Nat.Coprime.prod_left
      intro ℓ hℓI
      obtain ⟨hℓ, hℓW, hℓJ, hℓz⟩ := hIp ℓ hℓI
      rw [Nat.Prime.coprime_iff_not_dvd hℓ]
      intro hℓn
      have := hsift ℓ hℓ hℓn hℓW hℓJ
      linarith
