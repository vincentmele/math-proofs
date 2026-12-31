/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246k_ap_sieve_minus`, Prove2Me theorem c58e93d8-cfb0-5e0c-a8e6-7e495286b007
  https://prove2.me/theorems/c58e93d8-cfb0-5e0c-a8e6-7e495286b007
Submission 7e9e28f2-03f5-44f7-9c2c-9c9f657d8bc4 by vincentmele,
  submitted 2026-12-29 21:08 UTC, accepted 2026-12-29 21:12 UTC.
Statement by vincentmele, published 2026-12-29 21:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:12 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246k_ap_sieve_minus`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246k_class_minus
import Theorems.Thm_LarsenShiftedCarmichael_p246g_l2_phi_facts

open LarsenShiftedCarmichael

namespace KAux

/-- The support of the sieve: the `k ≤ ⌊x⌋ + 1` in the class `b` mod `r` with `d k - 1` a prime `≤ d x`. -/
private noncomputable def supp (d r : ℕ) (b : ℤ) (x : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 (⌊x⌋₊ + 1)).filter
    (fun k => (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧ (((d * k - 1 : ℕ)) : ℝ) ≤ (d : ℝ) * x)

private lemma mem_supp {d r : ℕ} {b : ℤ} {x : ℝ} {k : ℕ} :
    k ∈ supp d r b x ↔ 1 ≤ k ∧ k ≤ ⌊x⌋₊ + 1 ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧
      (((d * k - 1 : ℕ)) : ℝ) ≤ (d : ℝ) * x := by
  classical
  simp only [supp, Finset.mem_filter, Finset.mem_Icc]
  tauto

private lemma phi_prime_apply (m p : ℕ) (hp : p.Prime) :
    (Nat.totient (m * p) : ℝ) = if p ∣ m then (p : ℝ) * Nat.totient m else ((p : ℝ) - 1) * Nat.totient m := by
  rw [mul_comm m p]
  split_ifs with h
  · rw [Nat.totient_mul_of_prime_of_dvd hp h]; push_cast; ring
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    have := hp.one_le
    push_cast [Nat.cast_sub this]; ring

/-- Facts on the local density `g p = φ(dr) / φ(dr p)` at a prime `p ∤ r`, with `d` even. -/
private lemma g_facts {d r p : ℕ} (hd : 0 < d) (hdev : Even d) (hr : 0 < r) (hp : p.Prime) :
    0 < (Nat.totient (d * r) : ℝ) / Nat.totient (d * r * p) ∧
    (Nat.totient (d * r) : ℝ) / Nat.totient (d * r * p) ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧
    (Nat.totient (d * r) : ℝ) / Nat.totient (d * r * p) ≤ 1 / 2 := by
  have hφ : (0 : ℝ) < Nat.totient (d * r) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hd hr)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : (0 : ℝ) < p := by linarith
  rw [phi_prime_apply (d * r) p hp]
  by_cases h : p ∣ d * r
  · rw [if_pos h]
    have : (Nat.totient (d * r) : ℝ) / ((p : ℝ) * Nat.totient (d * r)) = 1 / p := by
      field_simp
    rw [this]
    refine ⟨by positivity, ?_, ?_⟩
    · have : 0 ≤ 2 / (p : ℝ) ^ 2 := by positivity
      linarith
    · rw [div_le_div_iff₀ hpp (by norm_num)]; linarith
  · rw [if_neg h]
    have h2 : p ≠ 2 := by
      rintro rfl
      exact h ((hdev.two_dvd).mul_right r)
    have hp3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := by have := hp.two_le; omega
      exact_mod_cast this
    have : (Nat.totient (d * r) : ℝ) / (((p : ℝ) - 1) * Nat.totient (d * r)) = 1 / ((p : ℝ) - 1) := by
      field_simp
    rw [this]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_add_div _ _ hpp.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
      nlinarith
    · rw [div_le_div_iff₀ hp1 (by norm_num)]; linarith

/-- The multiples of `e` in the support correspond to the primes in one residue class mod `d r e`. -/
private lemma card_mult (d r e c : ℕ) (b : ℤ) (x : ℝ) (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (hc : ∀ p : ℕ, ((p : ℤ) ≡ c [ZMOD ((d * r * e : ℕ) : ℤ)] ↔
      ((p : ℤ) ≡ b * d - 1 [ZMOD ((d * r : ℕ) : ℤ)] ∧ (p : ℤ) ≡ -1 [ZMOD ((d * e : ℕ) : ℤ)]))) :
    (((supp d r b x).filter (fun k => e ∣ k)).card) = piAP ((d : ℝ) * x) (d * r * e) c := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => d * k - 1) {k : ℕ | 1 ≤ k} := by
    intro a ha a' ha' h
    have h1 : 1 ≤ d * a := Nat.mul_pos hd ha
    have h2 : 1 ≤ d * a' := Nat.mul_pos hd ha'
    have : d * a = d * a' := by simp only at h; omega
    exact Nat.eq_of_mul_eq_mul_left hd this
  have hsubset : (↑((supp d r b x).filter (fun k => e ∣ k)) : Set ℕ) ⊆ {k : ℕ | 1 ≤ k} := by
    intro k hk
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hk
    exact (mem_supp.mp hk.1).1
  rw [piAP, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injOn (hinj.mono hsubset)]
  congr 1
  ext p
  simp only [Set.mem_image, Finset.coe_filter, Set.mem_setOf_eq]
  constructor
  · rintro ⟨k, ⟨hk, hek⟩, rfl⟩
    rw [mem_supp] at hk
    obtain ⟨hk1, hkx, hkb, hpr, hle⟩ := hk
    have hdk : 1 ≤ d * k := Nat.mul_pos hd hk1
    have hcast : (((d * k - 1 : ℕ)) : ℤ) = (d : ℤ) * k - 1 := by
      rw [Nat.cast_sub hdk]; push_cast; ring
    refine ⟨hpr, hle, (hc _).mpr ⟨?_, ?_⟩⟩
    · have h1 := (hkb.mul_left' (c := (d : ℤ))).sub_right 1
      rw [hcast]
      have e1 : (d : ℤ) * b - 1 = b * d - 1 := by ring
      rw [e1] at h1
      push_cast
      exact h1
    · obtain ⟨t, rfl⟩ := hek
      rw [hcast, Int.modEq_iff_dvd]
      exact ⟨-t, by push_cast; ring⟩
  · rintro ⟨hpr, hle, hpc⟩
    obtain ⟨h1, h2⟩ := (hc p).mp hpc
    have hp2 : 2 ≤ p := hpr.two_le
    have h2' : (p + 1 : ℕ) ≡ 0 [MOD d * e] := by
      have : ((p + 1 : ℕ) : ℤ) ≡ ((0 : ℕ) : ℤ) [ZMOD ((d * e : ℕ) : ℤ)] := by
        push_cast
        have := h2.add_right 1
        simpa using this
      exact Int.natCast_modEq_iff.mp this
    obtain ⟨t, ht⟩ := (Nat.modEq_zero_iff_dvd.mp h2')
    have hpt : p + 1 = d * (e * t) := by rw [ht]; ring
    have ht1 : 1 ≤ e * t := by
      rcases Nat.eq_zero_or_pos (e * t) with h0 | h0
      · exfalso
        rw [h0] at hpt
        omega
      · exact h0
    have hpk : p = d * (e * t) - 1 := by omega
    have hdk : 1 ≤ d * (e * t) := Nat.mul_pos hd ht1
    have hcast : (p : ℤ) = (d : ℤ) * ((e * t : ℕ) : ℤ) - 1 := by
      have h' : ((p + 1 : ℕ) : ℤ) = ((d * (e * t) : ℕ) : ℤ) := by rw [hpt]
      push_cast at h' ⊢
      linarith
    refine ⟨e * t, ⟨?_, ⟨t, rfl⟩⟩, hpk.symm⟩
    rw [mem_supp]
    have hle' : (((d * (e * t) - 1 : ℕ)) : ℝ) ≤ (d : ℝ) * x := by rw [← hpk]; exact hle
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    refine ⟨ht1, ?_, ?_, by rw [← hpk]; exact hpr, hle'⟩
    · -- e t ≤ ⌊x⌋ + 1 : d (e t) ≤ d x + 1 ≤ d x + d
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hnat : (((d * (e * t) - 1 : ℕ)) : ℝ) = (d : ℝ) * ((e * t : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hdk]; push_cast; ring
      rw [hnat] at hle'
      have hk1 : (((e * t - 1 : ℕ)) : ℝ) = ((e * t : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub ht1]; simp
      have hfl : e * t - 1 ≤ ⌊x⌋₊ := by
        apply Nat.le_floor
        rw [hk1]
        by_contra hcon
        push_neg at hcon
        have : (d : ℝ) * x < (d : ℝ) * (((e * t : ℕ) : ℝ) - 1) := mul_lt_mul_of_pos_left hcon hdR
        nlinarith
      omega
    · -- congruence modulo r
      have h1' : (d * r : ℤ) ∣ (b * d - 1) - (p : ℤ) := by
        have := Int.modEq_iff_dvd.mp h1
        simpa using this
      rw [hcast] at h1'
      have : (d : ℤ) * r ∣ (d : ℤ) * (b - ((e * t : ℕ) : ℤ)) := by
        convert h1' using 1; ring
      have hr' := (mul_dvd_mul_iff_left (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)).mp this
      exact Int.modEq_iff_dvd.mpr hr'

end KAux

open KAux Filter

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246k_ap_sieve_minus (d r : ℕ) (b : ℤ) (x z : ℝ) (hd : 0 < d) (hdev : Even d) (hr : 0 < r)
    (hcop : Int.gcd (b * d - 1) r = 1) (hbr : Int.gcd b r = 1) :
    ∃ S : BoundingSieve,
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) ∧
      (∀ p : ℕ, p.Prime → p ∣ S.prodPrimes →
        S.nu p ≤ 1 / (p : ℝ) + 2 / (p : ℝ) ^ 2 ∧ S.nu p ≤ 1 / 2) ∧
      S.totalMass = (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r) : ℝ) ∧
      (∀ e ∈ S.prodPrimes.divisors, |S.rem e| ≤ apError ((d : ℝ) * x) (d * r * e)) ∧
      S.siftedSum ≤
        ({k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧
          z ≤ (k.minFac : ℝ)}.ncard : ℝ) + 2 := by
  classical
  have hdr : 0 < d * r := Nat.mul_pos hd hr
  have hφ : (0 : ℝ) < Nat.totient (d * r) := by exact_mod_cast Nat.totient_pos.mpr hdr
  set Pset : Finset ℕ := (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ ¬ p ∣ r) with hPset
  have hPprime : ∀ p ∈ Pset, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  set P : ℕ := ∏ p ∈ Pset, p with hP
  have hPsq : Squarefree P := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hPprime p hp).squarefree)
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hPprime p hp) (hPprime q hq)).mpr hpq
  have hPpf : P.primeFactors = Pset := by
    have := Nat.primeFactors_prod (s := Pset) hPprime
    simpa [hP] using this
  have hP0 : P ≠ 0 := hPsq.ne_zero
  set g : ℕ → ℝ := fun p => (Nat.totient (d * r) : ℝ) / Nat.totient (d * r * p) with hg
  let S : BoundingSieve :=
    { support := supp d r b x
      prodPrimes := P
      prodPrimes_squarefree := hPsq
      weights := fun _ => 1
      weights_nonneg := fun _ => by norm_num
      totalMass := (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r) : ℝ)
      nu := ArithmeticFunction.prodPrimeFactors g
      nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors g
      nu_pos_of_prime := fun p hp _ => by
        rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
          Finset.prod_singleton]
        exact (g_facts hd hdev hr hp).1
      nu_lt_one_of_prime := fun p hp _ => by
        rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
          Finset.prod_singleton]
        exact lt_of_le_of_lt (g_facts hd hdev hr hp).2.2 (by norm_num) }
  have hnu_prime : ∀ p : ℕ, p.Prime → S.nu p = g p := by
    intro p hp
    show ArithmeticFunction.prodPrimeFactors g p = g p
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
  -- the density of `e`
  have hnu_e : ∀ e : ℕ, e ∣ P →
      S.nu e = (Nat.totient (d * r) : ℝ) / Nat.totient (d * r * e) := by
    intro e he
    have hesq : Squarefree e := Squarefree.squarefree_of_dvd he hPsq
    have hpf : ∀ p ∈ e.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have h1 : S.nu e = ∏ p ∈ e.primeFactors, S.nu p := (S.prod_primeFactors_nu he).symm
    have h2 := p246g_l2_phi_facts.2 (d * r) hdr e.primeFactors hpf
    rw [Nat.prod_primeFactors_of_squarefree hesq] at h2
    rw [h1]
    have h3 : ∏ p ∈ e.primeFactors, S.nu p =
        ∏ p ∈ e.primeFactors, ((Nat.totient (d * r * p) : ℝ) / Nat.totient (d * r))⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hnu_prime p (hpf p hp), hg, inv_div]
    rw [h3, Finset.prod_inv_distrib]
    have : (Nat.totient (d * r * e) : ℝ) / Nat.totient (d * r) =
        ∏ p ∈ e.primeFactors, ((Nat.totient (d * r * p) : ℝ) / Nat.totient (d * r)) := by
      rw [h2]; field_simp
    rw [← this, inv_div]
  refine ⟨S, ?_, ?_, rfl, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ Pset := hPpf ▸ hp
    have := (Finset.mem_range.mp (Finset.mem_filter.mp hp').1)
    exact Nat.lt_ceil.mp this
  · intro p hp hpP
    rw [hnu_prime p hp]
    exact ⟨(g_facts hd hdev hr hp).2.1, (g_facts hd hdev hr hp).2.2⟩
  · intro e he
    have heP : e ∣ P := (Nat.mem_divisors.mp he).1
    have he0 : 0 < e := Nat.pos_of_ne_zero (by
      rintro rfl
      exact hP0 (zero_dvd_iff.mp heP))
    have hcoprime : Nat.Coprime r e := by
      apply Nat.coprime_of_dvd
      intro q hq hqr hqe
      have hq' : q ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqe, he0.ne'⟩
      have hqP : q ∈ P.primeFactors := Nat.primeFactors_mono heP hP0 hq'
      rw [hPpf] at hqP
      exact (Finset.mem_filter.mp hqP).2.2 hqr
    obtain ⟨c, hclt, hccop, hc⟩ := p246k_class_minus d r e b hd hr he0 hcoprime hcop
    have hcard := card_mult d r e c b x hd hr he0 hc
    have hmult : S.multSum e = (piAP ((d : ℝ) * x) (d * r * e) c : ℝ) := by
      show ∑ n ∈ supp d r b x, (if e ∣ n then (1 : ℝ) else 0) = _
      rw [Finset.sum_boole, hcard]
    have hφe : (0 : ℝ) < Nat.totient (d * r * e) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hdr he0)
    have hrem : S.rem e = (piAP ((d : ℝ) * x) (d * r * e) c : ℝ) -
        (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r * e) : ℝ) := by
      rw [BoundingSieve.rem, hmult, hnu_e e heP]
      show _ - (Nat.totient (d * r) : ℝ) / Nat.totient (d * r * e) *
        ((Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r) : ℝ)) = _
      field_simp
    rw [hrem]
    unfold apError
    haveI : Finite {c : ℕ // c < d * r * e ∧ Nat.Coprime c (d * r * e)} :=
      Finite.of_injective (fun c => (⟨c.1, c.2.1⟩ : Fin (d * r * e)))
        (by intro a a' h; apply Subtype.ext; simpa using congrArg Fin.val h)
    exact le_ciSup (f := fun c : {c : ℕ // c < d * r * e ∧ Nat.Coprime c (d * r * e)} =>
      |(piAP ((d : ℝ) * x) (d * r * e) c.1 : ℝ) -
        (Nat.primeCounting ⌊(d : ℝ) * x⌋₊ : ℝ) / (Nat.totient (d * r * e) : ℝ)|)
      (Set.finite_range _).bddAbove ⟨c, hclt, hccop⟩
  · show (∑ k ∈ supp d r b x, if Nat.Coprime P k then (1 : ℝ) else 0) ≤ _
    rw [Finset.sum_boole]
    set T : Set ℕ := {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x ∧ (k : ℤ) ≡ b [ZMOD r] ∧ (d * k - 1).Prime ∧
          z ≤ (k.minFac : ℝ)} with hT
    have hTfin : T.Finite := by
      refine (Set.finite_Icc 1 ⌊x⌋₊).subset ?_
      intro k hk
      exact ⟨hk.1, Nat.le_floor hk.2.1⟩
    have hsub : (↑((supp d r b x).filter (fun k => Nat.Coprime P k)) : Set ℕ) ⊆
        T ∪ {1, ⌊x⌋₊ + 1} := by
      intro k hk
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hk
      obtain ⟨hkS, hkc⟩ := hk
      by_cases hk1 : k = 1
      · right; simp [hk1]
      by_cases hkx' : (k : ℝ) ≤ x
      · left
        obtain ⟨hk1', hkx, hkb, hpr, hle⟩ := mem_supp.mp hkS
        refine ⟨hk1', hkx', hkb, hpr, ?_⟩
        by_contra hlt
        push_neg at hlt
        have hq : (k.minFac).Prime := Nat.minFac_prime hk1
        have hqk : k.minFac ∣ k := Nat.minFac_dvd k
        have hqr : ¬ k.minFac ∣ r := by
          intro hqr
          have h1 : (k.minFac : ℤ) ∣ b - k :=
            (Int.natCast_dvd_natCast.mpr hqr).trans (Int.modEq_iff_dvd.mp hkb)
          have h2 : (k.minFac : ℤ) ∣ b := by
            have := dvd_add h1 (Int.natCast_dvd_natCast.mpr hqk)
            simpa using this
          have h3 : k.minFac ∣ Int.gcd b r := Int.dvd_gcd h2 (Int.natCast_dvd_natCast.mpr hqr)
          rw [hbr] at h3
          exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
        have hqPset : k.minFac ∈ Pset := by
          rw [hPset, Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_ceil.mpr hlt, hq, hqr⟩
        have hqP : k.minFac ∣ P := Finset.dvd_prod_of_mem _ hqPset
        have := Nat.dvd_gcd hqP hqk
        rw [Nat.Coprime.gcd_eq_one hkc] at this
        exact hq.one_lt.ne' (Nat.dvd_one.mp this)
      · right
        obtain ⟨hk1', hkx, hkb, hpr, hle⟩ := mem_supp.mp hkS
        have : k = ⌊x⌋₊ + 1 := by
          by_contra hne
          have hle2 : k ≤ ⌊x⌋₊ := by omega
          exact hkx' (((Nat.le_floor_iff' (by omega : k ≠ 0)).mp hle2))
        simp [this]
    calc (((supp d r b x).filter (fun k => Nat.Coprime P k)).card : ℝ)
        = ((↑((supp d r b x).filter (fun k => Nat.Coprime P k)) : Set ℕ).ncard : ℝ) := by
          rw [Set.ncard_coe_finset]
      _ ≤ ((T ∪ {1, ⌊x⌋₊ + 1}).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub (hTfin.union (Set.toFinite _))
      _ ≤ (T.ncard : ℝ) + 2 := by
          have h1 := Set.ncard_union_le T {1, ⌊x⌋₊ + 1}
          have h2 : ({1, ⌊x⌋₊ + 1} : Set ℕ).ncard ≤ 2 := by
            refine (Set.ncard_insert_le _ _).trans ?_
            rw [Set.ncard_singleton]
          exact_mod_cast h1.trans (by omega)
