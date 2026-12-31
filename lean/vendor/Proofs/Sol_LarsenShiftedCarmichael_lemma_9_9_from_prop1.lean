/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.lemma_9_9_from_prop1`, Prove2Me theorem 03bd68cd-6833-5e3d-8275-e97af9f3b863
  https://prove2.me/theorems/03bd68cd-6833-5e3d-8275-e97af9f3b863
Submission c4ff33dc-24f1-4f20-8189-1a9dc30b5ff5 by vincentmele,
  submitted 2026-12-29 20:11 UTC, accepted 2026-12-29 20:13 UTC.
Statement by vincentmele, published 2026-12-29 18:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 20:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_9_from_prop1`;
  23 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3

namespace P257E5
open LarsenShiftedCarmichael



/-- Residue chosen at the prime `ℓ` in the root selection. -/
private def cres (s : ℤ) (ℓ : ℕ) : ℤ :=
  if ℓ = 2 then (if s % 4 = 3 then s else if s % 4 = 1 then -s else -1)
  else (if (ℓ : ℤ) ∣ s - 1 then -s else s)

private theorem root_sel (Q : ℕ) (hQ : 0 < Q) (t s : ℤ) (hts : Int.gcd t Q = 1) (hs : s ^ 2 ≡ t [ZMOD Q]) :
    ∃ a : ℤ, a ≡ 3 [ZMOD 4] ∧ a ^ 2 ≡ t [ZMOD Q] ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ Nat.lcm 4 Q → ¬ ((ℓ : ℤ) ∣ a - 1) := by
  classical
  set q₀ := Nat.lcm 4 Q with hq₀
  have hq0 : q₀ ≠ 0 := Nat.lcm_ne_zero (by norm_num) hQ.ne'
  have hpow0 : ∀ ℓ ∈ q₀.primeFactors, (ℓ ^ q₀.factorization ℓ) ≠ 0 := fun ℓ hℓ =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hℓ).ne_zero
  have hpw : Set.Pairwise (↑q₀.primeFactors : Set ℕ)
      (Function.onFun Nat.Coprime fun ℓ => ℓ ^ q₀.factorization ℓ) := by
    intro x hx y hy hxy
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
      (Nat.prime_of_mem_primeFactors hy)).2 hxy)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset
    (fun ℓ => ((cres s ℓ) % ((ℓ ^ q₀.factorization ℓ : ℕ) : ℤ)).toNat)
    (fun ℓ => ℓ ^ q₀.factorization ℓ) q₀.primeFactors hpow0 hpw
  have hk' : ∀ ℓ ∈ q₀.primeFactors, (k : ℤ) ≡ cres s ℓ [ZMOD ((ℓ ^ q₀.factorization ℓ : ℕ) : ℤ)] := by
    intro ℓ hℓ
    have h1 := hk ℓ hℓ
    have hpos : (0 : ℤ) < ((ℓ ^ q₀.factorization ℓ : ℕ) : ℤ) := by
      have := Nat.pos_of_ne_zero (hpow0 ℓ hℓ); exact_mod_cast this
    have h2 : (k : ℤ) ≡ (((cres s ℓ) % ((ℓ ^ q₀.factorization ℓ : ℕ) : ℤ)).toNat : ℤ)
        [ZMOD ((ℓ ^ q₀.factorization ℓ : ℕ) : ℤ)] := by
      exact_mod_cast (Int.natCast_modEq_iff.2 h1)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')] at h2
    exact h2.trans (Int.mod_modEq _ _)
  refine ⟨(k : ℤ), ?_, ?_, ?_⟩
  · -- k ≡ 3 mod 4
    have h2 : 2 ∈ q₀.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_two, dvd_trans (by norm_num) (Nat.dvd_lcm_left 4 Q), hq0⟩
    have h4 : (4 : ℕ) ∣ 2 ^ q₀.factorization 2 := by
      have : 2 ^ 2 ∣ q₀ := by simpa using Nat.dvd_lcm_left 4 Q
      have h := (Nat.prime_two.pow_dvd_iff_le_factorization hq0).1 this
      exact (pow_dvd_pow 2 h : 2 ^ 2 ∣ _) 
    have h3 := (hk' 2 h2)
    have h5 : (k : ℤ) ≡ cres s 2 [ZMOD 4] :=
      (Int.ModEq.of_dvd (by exact_mod_cast h4) h3)
    refine h5.trans ?_
    unfold cres Int.ModEq
    split_ifs <;> omega
  · -- square
    have hQ0 : Q ≠ 0 := hQ.ne'
    have key : ∀ ℓ k' : ℕ, ℓ.Prime → ℓ ^ k' ∣ Q → ((ℓ ^ k' : ℕ) : ℤ) ∣ (k : ℤ) ^ 2 - t := by
      intro ℓ k' hℓ hdvd
      rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
      · simp
      have hℓq : ℓ ∈ q₀.primeFactors := by
        rw [Nat.mem_primeFactors]
        refine ⟨hℓ, ?_, hq0⟩
        exact dvd_trans (dvd_trans (dvd_pow_self ℓ hk'pos.ne') hdvd) (Nat.dvd_lcm_right 4 Q)
      have hle : k' ≤ q₀.factorization ℓ := by
        have : ℓ ^ k' ∣ q₀ := dvd_trans hdvd (Nat.dvd_lcm_right 4 Q)
        exact (hℓ.pow_dvd_iff_le_factorization hq0).1 this
      have h1 := hk' ℓ hℓq
      have h2 : (k : ℤ) ≡ cres s ℓ [ZMOD ((ℓ ^ k' : ℕ) : ℤ)] :=
        Int.ModEq.of_dvd (by exact_mod_cast pow_dvd_pow ℓ hle) h1
      have h3 : (k : ℤ) ^ 2 ≡ (cres s ℓ) ^ 2 [ZMOD ((ℓ ^ k' : ℕ) : ℤ)] := h2.pow 2
      have h4 : (cres s ℓ) ^ 2 ≡ t [ZMOD ((ℓ ^ k' : ℕ) : ℤ)] := by
        have hs' : s ^ 2 ≡ t [ZMOD ((ℓ ^ k' : ℕ) : ℤ)] :=
          Int.ModEq.of_dvd (by exact_mod_cast hdvd) hs
        by_cases h2' : ℓ = 2
        · subst h2'
          by_cases hs2 : (2 : ℤ) ∣ s
          · exfalso
            have h2t : (2 : ℤ) ∣ t := by
              have h22 : ((2 : ℕ) : ℤ) ∣ ((2 ^ k' : ℕ) : ℤ) := by
                exact_mod_cast dvd_pow_self 2 hk'pos.ne'
              have h0 : (2 : ℤ) ∣ s ^ 2 := dvd_pow hs2 (by norm_num)
              have := (Int.ModEq.of_dvd h22 hs').symm
              exact Int.modEq_zero_iff_dvd.1 (this.trans (Int.modEq_zero_iff_dvd.2 h0))
            have h2Q : 2 ∣ Q := dvd_trans (dvd_pow_self 2 hk'pos.ne') hdvd
            have : (2 : ℕ) ∣ Int.gcd t Q := Int.dvd_gcd (by exact_mod_cast h2t) (by exact_mod_cast h2Q)
            rw [hts] at this; omega
          · have hsq : (cres s 2) ^ 2 = s ^ 2 := by
              unfold cres
              have : s % 4 = 1 ∨ s % 4 = 3 := by omega
              rcases this with h | h <;> simp [h]
            rw [hsq]; exact hs'
        · have hsq : (cres s ℓ) ^ 2 = s ^ 2 := by
            unfold cres
            rw [if_neg h2']
            split_ifs <;> ring
          rw [hsq]; exact hs'
      have := h3.trans h4
      exact (Int.modEq_iff_dvd.1 this.symm)
    have hQ0 : Q ≠ 0 := hQ.ne'
    have hd : Q ∣ ((k : ℤ) ^ 2 - t).natAbs := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro ℓ k' hℓ hdvd
      have := key ℓ k' hℓ hdvd
      exact Int.natCast_dvd.1 this
    exact Int.modEq_iff_dvd.2 (dvd_sub_comm.1 (Int.natCast_dvd.2 hd))
  · intro ℓ hℓ hne hdvd hdiv
    have hℓq : ℓ ∈ q₀.primeFactors := by
      rw [Nat.mem_primeFactors]; exact ⟨hℓ, hdvd, hq0⟩
    have hf : 1 ≤ q₀.factorization ℓ := (hℓ.factorization_pos_of_dvd hq0 hdvd)
    have h1 := hk' ℓ hℓq
    have h2 : (k : ℤ) ≡ cres s ℓ [ZMOD (ℓ : ℤ)] :=
      Int.ModEq.of_dvd (by exact_mod_cast dvd_pow_self ℓ (by omega)) h1
    have h3 : (ℓ : ℤ) ∣ cres s ℓ - 1 := by
      have h4 : (ℓ : ℤ) ∣ cres s ℓ - (k : ℤ) := Int.modEq_iff_dvd.1 h2
      have := dvd_add h4 hdiv
      simpa using this
    unfold cres at h3
    rw [if_neg hne] at h3
    split_ifs at h3 with hd
    · have h5 : (ℓ : ℤ) ∣ 2 := by
        have := dvd_add hd h3
        have h6 : (s - 1) + (-s - 1) = -2 := by ring
        rw [h6] at this
        simpa using this
      have h7 : ℓ ∣ 2 := by exact_mod_cast h5
      exact hne ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h7)
    · exact hd h3




private lemma carLam_eq {n : ℕ} (hn : n ≠ 0) : carLam n = ArithmeticFunction.carmichael n :=
  (ArithmeticFunction.carmichael_eq_exponent hn).symm

private lemma carLam_pos {n : ℕ} (hn : n ≠ 0) : 0 < carLam n := by
  have : NeZero n := ⟨hn⟩
  unfold carLam
  exact Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite

private lemma carLam_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : carLam a ∣ carLam b := by
  have ha : a ≠ 0 := fun h0 => hb (by simpa [h0] using h)
  rw [carLam_eq ha, carLam_eq hb]; exact ArithmeticFunction.carmichael_dvd h

private lemma carLam_prime {p : ℕ} (hp : p.Prime) : carLam p = p - 1 := by
  rw [carLam_eq hp.ne_zero]
  by_cases h2 : p = 2
  · subst h2
    have := ArithmeticFunction.carmichael_two_pow_of_le_two_eq_totient (n := 1) (by norm_num)
    simpa [Nat.totient_prime Nat.prime_two] using this
  · have := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp h2
    simpa [Nat.totient_prime hp] using this

/-- For squarefree `M`, `λ(M) ∣ L` iff `p - 1 ∣ L` for every prime `p ∣ M`. -/
private lemma lam_dvd_iff {M : ℕ} (hM : Squarefree M) (L : ℕ) :
    carLam M ∣ L ↔ ∀ p ∈ M.primeFactors, p - 1 ∣ L := by
  have hM0 : M ≠ 0 := hM.ne_zero
  constructor
  · intro h p hp
    have hpM := Nat.dvd_of_mem_primeFactors hp
    have := carLam_dvd hpM hM0
    rw [carLam_prime (Nat.prime_of_mem_primeFactors hp)] at this
    exact this.trans h
  · intro h
    rw [carLam_eq hM0]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hM]
    rw [ArithmeticFunction.carmichael_finsetProd]
    · apply Finset.lcm_dvd
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [Function.comp]
      rw [← carLam_eq hpp.ne_zero, carLam_prime hpp]
      exact h p hp
    · intro x hx y hy hxy
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
        (Nat.prime_of_mem_primeFactors hy)).2 hxy

private lemma abc_kor {n : ℕ} (h : ABCarmichael.IsABCarmichael 1 1 n) :
    ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 := by
  intro p hp
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hn : 1 ≤ n := h.1.le
  have h1 := h.2.2.2.2 p hp
  have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have e2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [← e1, ← e2] at h1
  exact_mod_cast h1

private lemma abc_lam {n : ℕ} (h : ABCarmichael.IsABCarmichael 1 1 n) : carLam n ∣ n - 1 :=
  (lam_dvd_iff h.2.2.1 _).2 (abc_kor h)

private lemma abc_odd {n : ℕ} (h : ABCarmichael.IsABCarmichael 1 1 n) : Odd n := by
  by_contra hev
  have h2 : 2 ∣ n := by
    rcases Nat.even_or_odd n with he | ho
    · exact even_iff_two_dvd.1 he
    · exact absurd ho hev
  have hn1 : 1 < n := h.1
  have hnp : ¬ n.Prime := h.2.1
  have hsq : Squarefree n := h.2.2.1
  have hn4 : 4 ≤ n := by
    rcases h2 with ⟨k, hk⟩
    have : k ≠ 1 := by
      rintro rfl
      exact hnp (by rw [hk]; exact Nat.prime_two)
    omega
  obtain ⟨k, hk⟩ := h2
  have hk2 : 2 ≤ k := by omega
  set q := k.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqk : q ∣ k := Nat.minFac_dvd k
  have hqn : q ∣ n := by rw [hk]; exact Dvd.dvd.mul_left hqk 2
  have hq2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hqk
    obtain ⟨j, hj⟩ := hqk
    have : 2 * 2 ∣ n := ⟨j, by rw [hk, hj]; ring⟩
    have := hsq 2 this
    exact absurd this (by norm_num)
  have hmem : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]; exact ⟨hqp, hqn, by omega⟩
  have h3 := abc_kor h q hmem
  have hodd := hqp.odd_of_ne_two hq2
  have h4 : 2 ∣ q - 1 := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j, by omega⟩
  have h5 := h4.trans h3
  omega

private lemma abc_cop {n : ℕ} (h : ABCarmichael.IsABCarmichael 1 1 n) : Nat.Coprime n (Nat.totient n) := by
  have hsq : Squarefree n := h.2.2.1
  have hn0 : n ≠ 0 := by have := h.1; omega
  have hform := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hform
  have htot : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    have : n * Nat.totient n = n * ∏ p ∈ n.primeFactors, (p - 1) := by
      rw [mul_comm]; exact hform
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn0) this
  apply Nat.coprime_of_dvd
  intro p hp hpn hpt
  rw [htot] at hpt
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpt
  have h1 := hpq.trans (abc_kor h q hq)
  have h2 : p ∣ n - (n - 1) := Nat.dvd_sub hpn h1
  have : n - (n - 1) = 1 := by have := h.1; omega
  rw [this] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)




private lemma real_core (c δ : ℝ) (hδ : 0 < δ) (hδc : δ < c) (M : ℕ) (hM : 0 < M) (F : ℝ → ℕ)
    (hF : ∀ ε' : ℝ, 0 < ε' → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → y ^ (c - ε') < (F y : ℝ)) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ (c - δ) + 1 < (F (x / M) : ℝ) := by
  obtain ⟨y₀, hy₀⟩ := hF (δ / 2) (by positivity)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set K : ℝ := (M : ℝ) ^ (c - δ / 2) with hK
  have hKpos : 0 < K := Real.rpow_pos_of_pos hMr _
  refine ⟨max (M * y₀) (max 1 ((3 * K) ^ (2 / δ))), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left 1 _) (le_max_right _ _)) hx
  have hx2 : (3 * K) ^ (2 / δ) ≤ x := le_trans (le_trans (le_max_right 1 _) (le_max_right _ _)) hx
  have hx3 : M * y₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hy : y₀ ≤ x / M := by rw [le_div_iff₀ hMr]; linarith
  have h1 := hy₀ (x / M) hy
  rw [Real.div_rpow hxpos.le hMr.le] at h1
  have e1 : x ^ (c - δ / 2) = x ^ (c - δ) * x ^ (δ / 2) := by
    rw [← Real.rpow_add hxpos]; ring_nf
  have hA : 1 ≤ x ^ (c - δ) := Real.one_le_rpow hx1 (by linarith)
  have hB : 3 * K ≤ x ^ (δ / 2) := by
    have h3 : ((3 * K) ^ (2 / δ)) ^ (δ / 2) ≤ x ^ (δ / 2) :=
      Real.rpow_le_rpow (by positivity) hx2 (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h3
    have : 2 / δ * (δ / 2) = 1 := by field_simp
    rw [this, Real.rpow_one] at h3
    exact h3
  rw [e1] at h1
  have h2 : x ^ (c - δ) * x ^ (δ / 2) / K ≥ 3 * x ^ (c - δ) := by
    rw [ge_iff_le, le_div_iff₀ hKpos]
    nlinarith
  linarith

private lemma real_step (c : ℝ) (hc : 0 < c) (M : ℕ) (hM : 0 < M) (F : ℝ → ℕ)
    (hF : ∀ ε' : ℝ, 0 < ε' → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → y ^ (c - ε') < (F y : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ (c - ε) + 1 < (F (x / M) : ℝ) := by
  set δ := min ε (c / 2) with hδ
  have hδpos : 0 < δ := lt_min hε (by positivity)
  have hδc : δ < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨x₀, hx₀⟩ := real_core c δ hδpos hδc M hM F hF
  refine ⟨max x₀ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have h2 : x ^ (c - ε) ≤ x ^ (c - δ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by have := min_le_left ε (c / 2); linarith)
  linarith




private lemma prod_modEq {q₀ : ℕ} {a₀ : ℤ} {N : ℕ} (hN : Squarefree N)
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀]) :
    (N : ℤ) ≡ a₀ ^ N.primeFactors.card [ZMOD q₀] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have e : ((N : ℕ) : ZMod q₀) = ∏ p ∈ N.primeFactors, (p : ZMod q₀) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hN]
    rw [Nat.cast_prod]
  push_cast
  rw [e, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (h p hp)
  simpa using this

private lemma carm_of_prop1 {m : ℕ} (hm : 0 < m) (r : ℤ) (M : ℕ) (hW : WitnessBase r m M) (t : ℤ)
    (hsys : WitnessSystem r m M t) (q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (hev : Even ℓ₀)
    (hQ : Nat.lcm (carLam M) (m / Int.gcd r m) ∣ q₀)
    (hat : a₀ ^ 2 ≡ t [ZMOD (Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ)])
    (hpow : ∀ ω : ℕ, ω ≡ 2 [MOD ℓ₀] → a₀ ^ ω ≡ a₀ ^ 2 [ZMOD q₀])
    (N : ℕ) (hN1 : N ≠ 1) (hNsq : Squarefree N) (hNcop : Nat.Coprime N (2 * M))
    (hNω : N.primeFactors.card ≡ 2 [MOD ℓ₀])
    (hNp : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((M : ℤ) * N - 1)) :
    ABCarmichael.IsABCarmichael 1 1 (M * N) ∧ ((M * N : ℕ) : ℤ) ≡ r [ZMOD m] := by
  obtain ⟨hM0, hModd, hMsq, hMcop, hgM⟩ := hW
  obtain ⟨hs1, hs2⟩ := hsys
  have hN0 : N ≠ 0 := hNsq.ne_zero
  have hNt : (N : ℤ) ≡ t [ZMOD (Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ)] := by
    have h1 := prod_modEq hNsq (fun p hp => (hNp p hp).1)
    have h2 := hpow _ hNω
    exact (Int.ModEq.of_dvd (by exact_mod_cast hQ) (h1.trans h2)).trans hat
  have hNM : Nat.Coprime N M := Nat.Coprime.coprime_dvd_right (dvd_mul_left M 2) hNcop
  have hsqn : Squarefree (M * N) := (Nat.squarefree_mul hNM.symm).2 ⟨hMsq, hNsq⟩
  have hN2 : 2 ≤ N := by omega
  have hNev : Even N.primeFactors.card := by
    obtain ⟨k, hk⟩ := hev
    have h1 : N.primeFactors.card % ℓ₀ = 2 % ℓ₀ := hNω
    have h22 : 2 ∣ ℓ₀ := ⟨k, by omega⟩
    have h2 : N.primeFactors.card % 2 = 0 := by
      have e1 := Nat.mod_mod_of_dvd N.primeFactors.card h22
      have e2 := Nat.mod_mod_of_dvd 2 h22
      rw [← e1, h1, e2]
    exact Nat.even_iff.2 h2
  have hcardpos : 0 < N.primeFactors.card := by
    apply Finset.card_pos.2
    rw [Finset.nonempty_iff_ne_empty, Ne, Nat.primeFactors_eq_empty]
    tauto
  have hcard2 : 2 ≤ N.primeFactors.card := by
    obtain ⟨j, hj⟩ := hNev; omega
  have hMN0 : M * N ≠ 0 := Nat.mul_ne_zero hM0.ne' hN0
  have hnotprime : ¬ (M * N).Prime := by
    intro hp
    have h1 : N.primeFactors ⊆ (M * N).primeFactors := Nat.primeFactors_mono (dvd_mul_left N M) hMN0
    rw [Nat.Prime.primeFactors hp] at h1
    have := Finset.card_le_card h1
    simp at this; omega
  have hgt : 1 < M * N := by nlinarith
  have hlamN : ((carLam M : ℕ) : ℤ) ∣ ((M * N : ℕ) : ℤ) - 1 := by
    have h1 : (N : ℤ) ≡ t [ZMOD (carLam M : ℕ)] :=
      Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_left _ _) hNt
    have h2 : ((M * N : ℕ) : ℤ) ≡ 1 [ZMOD (carLam M : ℕ)] := by
      push_cast
      calc (M : ℤ) * N ≡ M * t [ZMOD (carLam M : ℕ)] := h1.mul_left _
        _ = t * M := by ring
        _ ≡ 1 [ZMOD (carLam M : ℕ)] := hs1
    exact Int.modEq_iff_dvd.1 h2.symm
  refine ⟨⟨hgt, hnotprime, hsqn, ?_, ?_⟩, ?_⟩
  · intro h; have : M * N = 1 := by exact_mod_cast h
    omega
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rcases hpp.dvd_mul.1 hdvd with hpM | hpN
    · have hpMf : p ∈ M.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpM, hM0.ne'⟩
      have h1 : p - 1 ∣ carLam M := (lam_dvd_iff hMsq _).1 dvd_rfl p hpMf
      have h2 : ((p - 1 : ℕ) : ℤ) ∣ (carLam M : ℤ) := Int.natCast_dvd_natCast.2 h1
      have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hpp.one_lt; omega
      rw [e1] at h2
      exact h2.trans hlamN
    · have hpNf : p ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpN, hN0⟩
      have := (hNp p hpNf).2
      push_cast; exact this
  · -- congruence modulo m
    have hgM' : Int.gcd r m ∣ M := by rw [← hgM]; exact Nat.gcd_dvd_left M m
    have hgm : Int.gcd r m ∣ m := by rw [← hgM]; exact Nat.gcd_dvd_right M m
    have hgr : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r m
    have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
    obtain ⟨M', hM'⟩ := hgM'
    obtain ⟨m', hm'⟩ := hgm
    obtain ⟨r', hr'⟩ := hgr
    set g := Int.gcd r m with hg
    have e1 : M / g = M' := by rw [hM']; exact Nat.mul_div_cancel_left _ hgpos
    have e2 : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hgpos
    have e3 : r / (g : ℤ) = r' := by rw [hr']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
    rw [e1, e2, e3] at hs2
    have hm'N : (N : ℤ) ≡ t [ZMOD (m' : ℤ)] := by
      refine Int.ModEq.of_dvd ?_ hNt
      rw [e2]; exact_mod_cast Nat.dvd_lcm_right _ _
    have h3 : (M' : ℤ) * N ≡ r' [ZMOD (m' : ℤ)] := by
      calc (M' : ℤ) * N ≡ M' * t [ZMOD (m' : ℤ)] := hm'N.mul_left _
        _ = t * M' := by ring
        _ ≡ r' [ZMOD (m' : ℤ)] := hs2
    have h4 := h3.mul_left' (c := (g : ℤ))
    have e4 : ((M * N : ℕ) : ℤ) = (g : ℤ) * ((M' : ℤ) * N) := by rw [hM']; push_cast; ring
    have e5 : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by rw [hm']; push_cast; ring
    rw [e4, e5, hr'] 
    exact h4




private theorem stage2 {m : ℕ} (hm : 0 < m) (r : ℤ) (M : ℕ) (hW : WitnessBase r m M) (t : ℤ)
    (hsys : WitnessSystem r m M t) (q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ) (hev : Even ℓ₀)
    (hQ : Nat.lcm (carLam M) (m / Int.gcd r m) ∣ q₀)
    (hat : a₀ ^ 2 ≡ t [ZMOD (Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ)])
    (hpow : ∀ ω : ℕ, ω ≡ 2 [MOD ℓ₀] → a₀ ^ ω ≡ a₀ ^ 2 [ZMOD q₀])
    (hprop : ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      x ^ ((1 : ℝ) / 108 - ε) < (prop1Count M q₀ a₀ ℓ₀ x : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) <
      ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  intro ε hε
  have hM0 : 0 < M := hW.1
  obtain ⟨x₁, hx₁⟩ := real_step (1 / 108) (by norm_num) M hM0
    (fun y => prop1Count M q₀ a₀ ℓ₀ y) hprop ε hε
  refine ⟨x₁, fun x hx => ?_⟩
  have h1 := hx₁ x hx
  set T := {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x} with hT
  set S := {N : ℕ | Squarefree N ∧ (N : ℝ) ≤ x / M ∧ Nat.Coprime N (2 * M) ∧
    N.primeFactors.card ≡ 2 [MOD ℓ₀] ∧
    ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀] ∧ ((p : ℤ) - 1) ∣ ((M : ℤ) * N - 1)} with hS
  have hF : prop1Count M q₀ a₀ ℓ₀ (x / M) = S.ncard := rfl
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hTfin : T.Finite := by
    refine (Set.finite_Iic ⌊x⌋₊).subset ?_
    intro n hn
    exact Nat.le_floor hn.2.2.2
  have hSfin : S.Finite := by
    refine (Set.finite_Iic ⌊x / M⌋₊).subset ?_
    intro n hn
    exact Nat.le_floor hn.2.1
  have himg : (fun N => M * N) '' (S \ {1}) ⊆ T := by
    rintro _ ⟨N, ⟨hNS, hN1⟩, rfl⟩
    obtain ⟨hsq, hle, hcop, hω, hp⟩ := hNS
    have hN1' : N ≠ 1 := hN1
    obtain ⟨hc1, hc2⟩ := carm_of_prop1 hm r M hW t hsys q₀ a₀ ℓ₀ hev hQ hat hpow N hN1' hsq hcop hω hp
    refine ⟨hc1, hc2, Dvd.intro _ rfl, ?_⟩
    push_cast
    calc (M : ℝ) * N ≤ M * (x / M) := mul_le_mul_of_nonneg_left hle hMr.le
      _ = x := by field_simp
  have hinj : Function.Injective (fun N : ℕ => M * N) := fun a b h => Nat.eq_of_mul_eq_mul_left hM0 h
  have hc1 : ((fun N => M * N) '' (S \ {1})).ncard = (S \ {1}).ncard :=
    Set.ncard_image_of_injective _ hinj
  have hc2 : ((fun N => M * N) '' (S \ {1})).ncard ≤ T.ncard := Set.ncard_le_ncard himg hTfin
  have hc3 : S.ncard ≤ (S \ {1}).ncard + 1 := by
    have hsub : S ⊆ insert 1 (S \ {1}) := by
      intro y hy
      by_cases h : y = 1
      · simp [h]
      · exact Or.inr ⟨hy, h⟩
    calc S.ncard ≤ (insert 1 (S \ {1})).ncard :=
          Set.ncard_le_ncard hsub ((hSfin.sdiff).insert 1)
      _ ≤ (S \ {1}).ncard + 1 := Set.ncard_insert_le _ _
  have h5 : (S.ncard : ℝ) ≤ T.ncard + 1 := by
    have : S.ncard ≤ T.ncard + 1 := by omega
    exact_mod_cast this
  rw [hF] at h1
  linarith




private lemma modEq_lcm {a b : ℤ} {m n : ℕ} (h1 : a ≡ b [ZMOD m]) (h2 : a ≡ b [ZMOD n]) :
    a ≡ b [ZMOD (Nat.lcm m n : ℕ)] := by
  rw [Int.modEq_iff_dvd] at *
  have h1' := Int.natCast_dvd.1 h1
  have h2' := Int.natCast_dvd.1 h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd h1' h2')

private lemma gcd_facts (Q : ℕ) (hQ : 0 < Q) (t s : ℤ) (hts : IsCoprime t (Q : ℤ)) (hs : s ^ 2 ≡ t [ZMOD Q]) :
    ∃ a : ℤ, a ≡ 3 [ZMOD 4] ∧ a ^ 2 ≡ t [ZMOD Q] ∧ Int.gcd a (Nat.lcm 4 Q : ℕ) = 1 ∧
      Int.gcd (a - 1) (Nat.lcm 4 Q : ℕ) = 2 := by
  have hts' : Int.gcd t Q = 1 := Int.isCoprime_iff_gcd_eq_one.1 hts
  obtain ⟨a, ha4, haQ, hno⟩ := root_sel Q hQ t s hts' hs
  have h4q : 4 ∣ Nat.lcm 4 Q := Nat.dvd_lcm_left 4 Q
  have haodd : a % 2 = 1 := by unfold Int.ModEq at ha4; omega
  have hcop2 : IsCoprime a 2 := ⟨1, -(a / 2), by omega⟩
  have hcop4 : IsCoprime a ((4 : ℕ) : ℤ) := by
    have := hcop2.pow_right (n := 2); simpa using this
  have hcopQ : IsCoprime a (Q : ℤ) := by
    have h1 : IsCoprime (a * a) (Q : ℤ) := by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 haQ
      obtain ⟨u, v, huv⟩ := hts
      exact ⟨u, v + u * k, by linear_combination huv - u * hk⟩
    exact h1.of_mul_left_left
  have hdvd4Q : ((Nat.lcm 4 Q : ℕ) : ℤ) ∣ ((4 : ℕ) : ℤ) * (Q : ℤ) := by
    exact_mod_cast Nat.lcm_dvd (dvd_mul_right 4 Q) (dvd_mul_left Q 4)
  have hcopq : IsCoprime a ((Nat.lcm 4 Q : ℕ) : ℤ) :=
    IsCoprime.of_isCoprime_of_dvd_right (hcop4.mul_right hcopQ) hdvd4Q
  have hgcd1 : Int.gcd a (Nat.lcm 4 Q : ℕ) = 1 := Int.isCoprime_iff_gcd_eq_one.1 hcopq
  refine ⟨a, ha4, haQ, hgcd1, ?_⟩
  set q₀ := Nat.lcm 4 Q with hq₀
  set d := Int.gcd (a - 1) q₀ with hd
  have hd1 : (d : ℤ) ∣ a - 1 := Int.gcd_dvd_left _ _
  have hd2 : d ∣ q₀ := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)
  have h2d : 2 ∣ d := by
    have := Int.dvd_gcd (show (2 : ℤ) ∣ a - 1 by omega) (show (2 : ℤ) ∣ (q₀ : ℤ) by
      exact_mod_cast dvd_trans (by norm_num : 2 ∣ 4) h4q)
    exact_mod_cast this
  have hd2' : d ∣ 2 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro ℓ k hℓ hdv
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hℓd : ℓ ∣ d := dvd_trans (dvd_pow_self ℓ hk.ne') hdv
    by_cases hl2 : ℓ = 2
    · subst hl2
      have h2k : ((2 ^ k : ℕ) : ℤ) ∣ a - 1 := dvd_trans (by exact_mod_cast hdv) hd1
      have hk1 : k ≤ 1 := by
        by_contra hk2
        have : 2 ^ 2 ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
        have h4 : (4 : ℤ) ∣ a - 1 := dvd_trans (by exact_mod_cast this) h2k
        unfold Int.ModEq at ha4; omega
      exact pow_dvd_pow 2 hk1
    · exfalso
      apply hno ℓ hℓ hl2 (dvd_trans hℓd hd2)
      exact dvd_trans (by exact_mod_cast hℓd) hd1
  exact Nat.dvd_antisymm hd2' h2d

private lemma order_facts (q₀ : ℕ) (hq0 : 0 < q₀) (a : ℤ) (h4q : 4 ∣ q₀) (ha4 : a ≡ 3 [ZMOD 4])
    (hcop : Int.gcd a q₀ = 1) :
    ∃ ℓ₀ : ℕ, 0 < ℓ₀ ∧ Even ℓ₀ ∧ (∀ ω : ℕ, ω ≡ 2 [MOD ℓ₀] → a ^ ω ≡ a ^ 2 [ZMOD q₀]) ∧
      (∀ k : ℕ, a ^ k ≡ 1 [ZMOD q₀] → ℓ₀ ∣ k) := by
  have : NeZero q₀ := ⟨hq0.ne'⟩
  have hunit : IsUnit ((a : ℤ) : ZMod q₀) := by
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hcop
    refine isUnit_iff_exists_inv.2 ⟨((u : ℤ) : ZMod q₀), ?_⟩
    have := congrArg (fun z : ℤ => (z : ZMod q₀)) huv
    simp at this
    simpa [mul_comm] using this
  obtain ⟨un, hun⟩ := hunit
  have hfin : IsOfFinOrder ((a : ℤ) : ZMod q₀) := by
    rw [← hun]; exact (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.totient q₀, Nat.totient_pos.2 hq0, by
      have := ZMod.pow_totient un
      rw [← Units.val_pow_eq_pow_val, this]; rfl⟩)
  have hℓpos : 0 < orderOf ((a : ℤ) : ZMod q₀) := hfin.orderOf_pos
  refine ⟨orderOf ((a : ℤ) : ZMod q₀), hℓpos, ?_, ?_, ?_⟩
  · by_contra hodd
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 hodd
    have hpo : a ^ (orderOf ((a : ℤ) : ZMod q₀)) ≡ 1 [ZMOD q₀] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast
      exact pow_orderOf_eq_one _
    have h4 : a ^ (orderOf ((a : ℤ) : ZMod q₀)) ≡ 1 [ZMOD 4] :=
      Int.ModEq.of_dvd (by exact_mod_cast h4q) hpo
    have h2 : a ^ 2 ≡ 1 [ZMOD 4] := (ha4.pow 2).trans (by decide)
    have h3 : a ^ (orderOf ((a : ℤ) : ZMod q₀)) ≡ 3 [ZMOD 4] := by
      rw [hj, pow_succ, pow_mul]
      exact ((h2.pow j).mul ha4).trans (by simp)
    have := h4.symm.trans h3
    unfold Int.ModEq at this; omega
  · intro ω hω
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast
    exact hfin.pow_eq_pow_iff_modEq.2 hω
  · intro k hk
    have : ((a : ℤ) : ZMod q₀) ^ k = 1 := by
      have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hk
      simpa using this
    exact orderOf_dvd_of_pow_eq_one this

private lemma stage1 (Q : ℕ) (hQ : 0 < Q) (t s : ℤ) (hts : IsCoprime t (Q : ℤ)) (hs : s ^ 2 ≡ t [ZMOD Q]) :
    ∃ (q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), Q ∣ q₀ ∧ 0 < q₀ ∧ Int.gcd a₀ q₀ = 1 ∧ Int.gcd (a₀ - 1) q₀ = 2 ∧
      0 < ℓ₀ ∧ Even ℓ₀ ∧ a₀ ^ 2 ≡ t [ZMOD Q] ∧
      (∀ ω : ℕ, ω ≡ 2 [MOD ℓ₀] → a₀ ^ ω ≡ a₀ ^ 2 [ZMOD q₀]) ∧
      (∀ o : ℕ, Odd o → t ^ o ≡ 1 [ZMOD Q] → ¬ 4 ∣ ℓ₀) := by
  obtain ⟨a, ha4, haQ, hg1, hg2⟩ := gcd_facts Q hQ t s hts hs
  have hq0 : 0 < Nat.lcm 4 Q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by norm_num) hQ.ne')
  have h4q : 4 ∣ Nat.lcm 4 Q := Nat.dvd_lcm_left 4 Q
  obtain ⟨ℓ₀, hℓ, hev, hpow, hdv⟩ := order_facts _ hq0 a h4q ha4 hg1
  refine ⟨Nat.lcm 4 Q, a, ℓ₀, Nat.dvd_lcm_right 4 Q, hq0, hg1, hg2, hℓ, hev, haQ, hpow, ?_⟩
  intro o ho hto h4
  have h1 : (a ^ 2) ^ o ≡ 1 [ZMOD Q] := (haQ.pow o).trans hto
  have h2 : (a ^ 2) ^ o ≡ 1 [ZMOD 4] := by
    have h2 : a ^ 2 ≡ 1 [ZMOD 4] := (ha4.pow 2).trans (by decide)
    simpa using h2.pow o
  have h3 : a ^ (2 * o) ≡ 1 [ZMOD (Nat.lcm 4 Q : ℕ)] := by
    rw [pow_mul]; exact modEq_lcm h2 h1
  have h7 : 4 ∣ 2 * o := dvd_trans h4 (hdv _ h3)
  obtain ⟨c, hc⟩ := ho
  omega




private lemma coprime_t {m : ℕ} (hm : 0 < m) (r : ℤ) (M : ℕ) (hW : WitnessBase r m M) (t : ℤ)
    (hsys : WitnessSystem r m M t) :
    IsCoprime t ((Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ) : ℤ) := by
  obtain ⟨hM0, hModd, hMsq, hMcop, hgM⟩ := hW
  obtain ⟨hs1, hs2⟩ := hsys
  have hgm : Int.gcd r m ∣ m := by rw [← hgM]; exact Nat.gcd_dvd_right M m
  have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
  have h1 : IsCoprime t ((carLam M : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hs1
    exact ⟨(M : ℤ), k, by linear_combination (-1 : ℤ) * hk⟩
  have hgg := Int.gcd_div_gcd_div_gcd (i := r) (j := (m : ℤ)) (by simpa using hgpos)
  have hcop' : IsCoprime (r / (Int.gcd r m : ℤ)) (((m / Int.gcd r m : ℕ)) : ℤ) := by
    have e : (((m / Int.gcd r m : ℕ)) : ℤ) = (m : ℤ) / (Int.gcd r m : ℤ) := by
      exact Int.natCast_div m (Int.gcd r m)
    rw [e]
    exact Int.isCoprime_iff_gcd_eq_one.2 hgg
  have h2 : IsCoprime t (((m / Int.gcd r m : ℕ)) : ℤ) := by
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hs2
    obtain ⟨u, v, huv⟩ := hcop'
    have : IsCoprime (t * ((M / Int.gcd r m : ℕ) : ℤ)) (((m / Int.gcd r m : ℕ)) : ℤ) :=
      ⟨u, v + u * c, by linear_combination huv - u * hc⟩
    exact this.of_mul_left_left
  have h3 := h1.mul_right h2
  exact IsCoprime.of_isCoprime_of_dvd_right h3
    (by exact_mod_cast Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

private lemma Qpos {m : ℕ} (hm : 0 < m) (r : ℤ) (M : ℕ) (hW : WitnessBase r m M) :
    0 < Nat.lcm (carLam M) (m / Int.gcd r m) := by
  have hgm : Int.gcd r m ∣ m := by rw [← hW.2.2.2.2]; exact Nat.gcd_dvd_right M m
  have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
  apply Nat.pos_of_ne_zero
  apply Nat.lcm_ne_zero (carLam_pos hW.1.ne').ne'
  exact (Nat.div_pos (Nat.le_of_dvd hm hgm) hgpos).ne'

private lemma finish {m : ℕ} (hm : 0 < m) (r : ℤ) (M : ℕ) (hW : WitnessBase r m M) (t : ℤ)
    (hsys : WitnessSystem r m M t) (s : ℤ)
    (hs : s ^ 2 ≡ t [ZMOD (Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ)])
    (Ok : ℕ → Prop)
    (hOk : ∀ ℓ₀ : ℕ, (∀ o : ℕ, Odd o →
        t ^ o ≡ 1 [ZMOD (Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ)] → ¬ 4 ∣ ℓ₀) → Ok ℓ₀)
    (hprop : ∀ (q₀ : ℕ) (a₀ : ℤ) (ℓ₀ : ℕ), 0 < q₀ → Int.gcd a₀ q₀ = 1 → Int.gcd (a₀ - 1) q₀ = 2 →
      0 < ℓ₀ → Ok ℓ₀ → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) < (prop1Count M q₀ a₀ ℓ₀ x : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) <
      ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ) := by
  have hQ := Qpos hm r M hW
  obtain ⟨q₀, a₀, ℓ₀, hQq, hq0, hg1, hg2, hℓ, hev, hat, hpow, hodd⟩ :=
    stage1 _ hQ t s (coprime_t hm r M hW t hsys) hs
  exact stage2 hm r M hW t hsys q₀ a₀ ℓ₀ hev hQq hat hpow (hprop q₀ a₀ ℓ₀ hq0 hg1 hg2 hℓ (hOk ℓ₀ hodd))



end P257E5

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_lemma_9_9_from_prop1 (m : ℕ) (hm : 0 < m) (r : ℤ) (M : ℕ) :
    (Prop1Holds (1 / 108) → OddOrderWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) ∧
    (Prop1HoldsAllL0 (1 / 108) → SquareWitness r m M →
      ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        x ^ ((1 : ℝ) / 108 - ε) <
          ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r [ZMOD m] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard : ℝ)) := by
  refine ⟨fun hP hW ε hε => ?_, fun hP hW ε hε => ?_⟩
  · obtain ⟨hbase, t, hsys, hodd⟩ := hW
    have hto : t ^ (orderOf (t : ZMod (Nat.lcm (carLam M) (m / Int.gcd r m)))) ≡ 1
        [ZMOD (Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; exact pow_orderOf_eq_one _
    have hs : ((t ^ ((orderOf (t : ZMod (Nat.lcm (carLam M) (m / Int.gcd r m))) + 1) / 2) : ℤ)) ^ 2 ≡ t
        [ZMOD (Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ)] := by
      have e : ((t ^ ((orderOf (t : ZMod (Nat.lcm (carLam M) (m / Int.gcd r m))) + 1) / 2) : ℤ)) ^ 2
          = t ^ (orderOf (t : ZMod (Nat.lcm (carLam M) (m / Int.gcd r m)))) * t := by
        obtain ⟨k, hk⟩ := hodd
        rw [← pow_mul, ← pow_succ]; congr 1; omega
      rw [e]
      simpa using hto.mul_right t
    exact P257E5.finish hm r M hbase t hsys _ hs (fun ℓ₀ => ¬ 4 ∣ ℓ₀)
      (fun ℓ₀ h => h _ hodd hto)
      (fun q₀ a₀ ℓ₀ hq hg1 hg2 hℓ hOk =>
        hP M hbase.1 hbase.2.1 hbase.2.2.1 ℓ₀ hℓ hOk q₀ hq a₀ hg1 hg2) ε hε
  · obtain ⟨hbase, t, hsys, hsq⟩ := hW
    have hQ := P257E5.Qpos hm r M hbase
    haveI : NeZero (Nat.lcm (carLam M) (m / Int.gcd r m)) := ⟨hQ.ne'⟩
    obtain ⟨y, hy⟩ := hsq
    have hs : (((y.val : ℕ) : ℤ)) ^ 2 ≡ t [ZMOD (Nat.lcm (carLam M) (m / Int.gcd r m) : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, hy]; ring
    exact P257E5.finish hm r M hbase t hsys _ hs (fun _ => True) (fun _ _ => trivial)
      (fun q₀ a₀ ℓ₀ hq hg1 hg2 hℓ _ =>
        hP M hbase.1 hbase.2.1 hbase.2.2.1 ℓ₀ hℓ q₀ hq a₀ hg1 hg2) ε hε
