/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245j_v1_lower`, Prove2Me theorem 6f731b2f-2a47-5c46-8217-da82327951a6
  https://prove2.me/theorems/6f731b2f-2a47-5c46-8217-da82327951a6
Submission 5592ea27-e245-4e00-9e6c-6f46360678dd by vincentmele,
  submitted 2026-12-27 03:31 UTC, accepted 2026-12-27 03:34 UTC.
Statement by vincentmele, published 2026-12-27 03:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245j_v1_lower`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_5_1_family_qmP
import Theorems.Thm_L2MinusVanishing_p245j_pcount
import Theorems.Thm_L2MinusVanishing_p245j_crt_class
import Theorems.Thm_L2MinusVanishing_p245j_qw_bounds

open L2MinusVanishing

namespace P245JV1

private lemma mem_Qw_iff {w : ℝ} {ℓ : ℕ} : ℓ ∈ Qw w ↔ ℓ.Prime ∧ 5 ≤ ℓ ∧ (ℓ : ℝ) ≤ w := by
  constructor
  · intro h
    unfold Qw primesIcc5 at h
    simp only [Finset.mem_filter, Finset.mem_Icc] at h
    exact ⟨h.2, h.1.1, (Nat.le_floor_iff' (by have := h.1.1; omega)).1 h.1.2⟩
  · rintro ⟨hp, h5, hw⟩
    unfold Qw primesIcc5
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h5, Nat.le_floor hw⟩, hp⟩

/-- A prime dividing `M` is at most `w`. -/
private lemma dvd_M_le {w : ℝ} (hw : 5 ≤ w) {p : ℕ} (hp : p.Prime) (h : p ∣ Mw w) : (p : ℝ) ≤ w := by
  unfold Mw at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h24 | hP
  · have : p ≤ 24 := Nat.le_of_dvd (by norm_num) h24
    have hp3 : p = 2 ∨ p = 3 := by
      interval_cases p <;> first | omega | (exfalso; revert h24 hp; decide)
    rcases hp3 with rfl | rfl <;> push_cast <;> linarith
  · unfold Pw at hP
    obtain ⟨ℓ, hℓ, hdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hP
    have hℓp := (mem_Qw_iff.1 hℓ)
    have : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓp.1).1 hdvd
    subst this
    exact hℓp.2.2

private lemma Pw_pos (w : ℝ) : 0 < Pw w := by
  unfold Pw; apply Finset.prod_pos; intro ℓ hℓ; exact (mem_Qw_iff.1 hℓ).1.pos

/-- `q` is prime to `M`. -/
private lemma q_coprime {w : ℝ} (hw : 5 ≤ w) {q : ℕ} (hq : q.Prime) (hqw : w < q) : Nat.Coprime q (Mw w) := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro h
  have := dvd_M_le hw hq h
  linarith

private lemma genBy_coprime {w : ℝ} {m : ℕ} (hm : m ∈ genBy (PwSet w)) : Nat.Coprime m (Mw w) := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpM
  have : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpm, by have := hm.1; omega⟩
  exact (hm.2 p this).2.1 hpM

private lemma log_le_sqrt {x : ℝ} (hx : 256 ≤ x) : Real.log x ≤ Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 : x ^ (1 / 4 : ℝ) / (1 / 4) = 4 * x ^ (1 / 4 : ℝ) := by ring
  rw [h2] at h1
  have h3 : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have : (256 : ℝ) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)
    have h4 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
      rw [show (256 : ℝ) = 4 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5 : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  rw [h5]
  nlinarith [Real.rpow_nonneg hx0.le (1 / 4 : ℝ)]

/-- `2 log log x ≤ x ^ (1/15)` for `log x ≥ 300`. -/
private lemma loglog_small {x : ℝ} (hx0 : 0 < x) (hx : 300 ≤ Real.log x) :
    2 * Real.log (Real.log x) ≤ x ^ (1 / 15 : ℝ) := by
  set t := Real.log x with ht
  have ht0 : 0 < t := by linarith
  have h1 : Real.log t ≤ t := by have := Real.log_le_sub_one_of_pos ht0; linarith
  have h2 : x ^ (1 / 15 : ℝ) = Real.exp (t / 15) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; rw [← ht]; ring
  have h3 : (t / 15) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (t / 15) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 3
  have h4 : 2 * t ≤ (t / 15) ^ 3 / (Nat.factorial 3 : ℝ) := by
    simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.cast_ofNat]
    norm_num
    nlinarith [mul_pos ht0 ht0, sq_nonneg (t - 300)]
  rw [h2]; linarith

end P245JV1

open P245JV1 Classical in
theorem _root_.P2MRelease.sol_L2MinusVanishing_p245j_v1_lower :
    ∃ w₁ x₁ : ℝ, ∀ x w : ℝ, x₁ ≤ x → w₁ ≤ w → w ≤ Lx x → Real.log (Pw w : ℝ) ≤ Lx x / 2 →
      x / (4 * (qw w : ℝ) * (Nat.totient (Mw w) : ℝ) * Real.log x) *
          ∑ m ∈ (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter
            (fun m : ℕ => m ∈ genBy (PwSet w) ∧ m % 4 = 1), (1 : ℝ) / m ≤ (V1count x : ℝ) := by
  obtain ⟨w₀, hw₀⟩ := lemma_5_1_family_qmP
  obtain ⟨wq, hwq⟩ := p245j_qw_bounds
  obtain ⟨x₁, hx₁⟩ := p245j_pcount
  refine ⟨max (max w₀ wq) 5, max x₁ (Real.exp 600), fun x w hx hw hwL hPw => ?_⟩
  have hw0 : w₀ ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have hwq' : wq ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hw5 : 5 ≤ w := (le_max_right _ _).trans hw
  have hxe : Real.exp 600 ≤ x := (le_max_right _ _).trans hx
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx600 : (601 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (600 : ℝ); linarith
  have hx0 : 0 < x := by linarith
  set t := Real.log x with ht
  have ht600 : 600 ≤ t := by
    have := Real.log_le_log (Real.exp_pos _) hxe
    rwa [Real.log_exp] at this
  have ht0 : 0 < t := by linarith
  obtain ⟨hqp, hq40, hqw, hq2w⟩ := hwq w hwq'
  set q := qw w with hq
  set M := Mw w with hM
  have hLx : Lx x = Real.log t := rfl
  -- M ≤ log x
  have hPwpos : 0 < Pw w := Pw_pos w
  have hPwsq : ((Pw w : ℕ) : ℝ) ^ 2 ≤ t := by
    have h1 : Real.log (((Pw w : ℕ) : ℝ) ^ 2) ≤ Real.log t := by
      rw [Real.log_pow]; push_cast; linarith [hLx ▸ hPw]
    exact (Real.log_le_log_iff (by positivity) ht0).1 h1
  have hMt : (M : ℝ) ≤ t := by
    have : (M : ℝ) = 24 * (Pw w : ℝ) := by rw [hM]; unfold Mw; push_cast; ring
    rw [this]
    by_contra hc
    have hc' := not_le.1 hc
    nlinarith [sq_nonneg ((Pw w : ℝ))]
  have hx256 : (256 : ℝ) ≤ x := by linarith
  have hMsqrt : (M : ℝ) ≤ Real.sqrt x := hMt.trans (log_le_sqrt hx256)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hM1 : 1 ≤ M := by rw [hM]; unfold Mw; have := hPwpos; omega
  have hcubert_lt : x ^ (1 / 3 : ℝ) < Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  have hcubert0 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
  -- q ≤ 2 w ≤ 2 L ≤ x^(1/15)
  have hLsmall := loglog_small hx0 (by linarith : 300 ≤ Real.log x)
  have hq_small : (q : ℝ) ≤ x ^ (1 / 15 : ℝ) := by
    have : w ≤ Real.log t := hLx ▸ hwL
    linarith
  set S1set := (Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊).filter
            (fun m : ℕ => m ∈ genBy (PwSet w) ∧ m % 4 = 1) with hS1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hmle : ∀ m ∈ S1set, (m : ℝ) ≤ x ^ (1 / 3 : ℝ) ∧ 1 ≤ m := by
    intro m hm
    simp only [hS1, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨(Nat.le_floor_iff hcubert0.le).1 hm.1.2, hm.1.1⟩
  have hcl : ∀ m ∈ S1set, ∃ c : ℕ, Nat.Coprime c M ∧ ∀ P : ℕ, P ≡ c [MOD M] → InAw w (q * m * P) := by
    intro m hm
    simp only [hS1, Finset.mem_filter] at hm
    exact p245j_crt_class w hw5 (q * m)
      (Nat.Coprime.mul (q_coprime hw5 hqp hqw) (genBy_coprime hm.2.1))
  choose! c hc1 hc2 using hcl
  -- the sets of primes
  set Pset : ℕ → Finset ℕ := fun m => (Finset.Icc 1 ⌊x / (q * m : ℝ)⌋₊).filter
      (fun P : ℕ => P.Prime ∧ Real.sqrt x < P ∧ P ≡ c m [MOD M]) with hPset
  have hcard : ∀ m ∈ S1set, x / (4 * (q : ℝ) * (Nat.totient M : ℝ) * Real.log x) * ((1 : ℝ) / m) ≤
      ((Pset m).card : ℝ) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := hmle m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm2
    have hqm : (q : ℝ) * m ≤ x ^ (2 / 5 : ℝ) := by
      have : x ^ (2 / 5 : ℝ) = x ^ (1 / 15 : ℝ) * x ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      rw [this]
      exact mul_le_mul hq_small hm1 hmpos.le (Real.rpow_nonneg hx0.le _)
    have hY1 : x ^ (3 / 5 : ℝ) ≤ x / ((q : ℝ) * m) := by
      rw [le_div_iff₀ (by positivity)]
      calc x ^ (3 / 5 : ℝ) * ((q : ℝ) * m) ≤ x ^ (3 / 5 : ℝ) * x ^ (2 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left hqm (Real.rpow_nonneg hx0.le _)
        _ = x := by rw [← Real.rpow_add hx0]; norm_num
    have hY2 : x / ((q : ℝ) * m) ≤ x := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (q : ℝ) * m := by
        have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.pos
        have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm2
        exact one_le_mul_of_one_le_of_one_le h1 h2
      nlinarith
    have := hx₁ x (x / ((q : ℝ) * m)) M (c m) hx1 hM1 (hMt.trans (le_refl _)) (hc1 m hm) hY1 hY2
    have e : x / (4 * (q : ℝ) * (Nat.totient M : ℝ) * Real.log x) * ((1 : ℝ) / m) =
        (x / ((q : ℝ) * m)) / (4 * (Nat.totient M : ℝ) * Real.log x) := by
      field_simp
    rw [e]
    simpa [hPset] using this
  -- the sum bound
  have hsum : x / (4 * (q : ℝ) * (Nat.totient M : ℝ) * Real.log x) * ∑ m ∈ S1set, (1 : ℝ) / m ≤
      ∑ m ∈ S1set, ((Pset m).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcard
  refine hsum.trans ?_
  -- injection of pairs into V1
  have hcardsum : ∑ m ∈ S1set, (Pset m).card = (S1set.sigma Pset).card := (Finset.card_sigma _ _).symm
  have hV : (S1set.sigma Pset).card ≤ V1count x := by
    unfold V1count
    apply Finset.card_le_card_of_injOn (fun a : (Σ _ : ℕ, ℕ) => q * a.1 * a.2)
    · intro a ha
      obtain ⟨m, P⟩ := a
      rw [Finset.mem_coe, Finset.mem_sigma] at ha
      obtain ⟨hmS, hPS⟩ := ha
      have hmS' := hmS
      simp only [hS1, Finset.mem_filter, Finset.mem_Icc] at hmS'
      obtain ⟨⟨hm1, hm2⟩, hmgen, hm4⟩ := hmS'
      simp only [hPset, Finset.mem_filter, Finset.mem_Icc] at hPS
      obtain ⟨⟨hP1, hP2⟩, hPp, hPsq, hPc⟩ := hPS
      have hMP : Mw w < P := by
        have : (M : ℝ) < P := lt_of_le_of_lt hMsqrt hPsq
        exact_mod_cast this
      obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hw₀ w hw0 hw5 m P hmgen hm4 hPp hMP (hc2 m hmS P hPc)
      have hmq : (0 : ℝ) < (q : ℝ) * m := by
        have : (0 : ℝ) < m := by exact_mod_cast hm1
        positivity
      have hPle : (P : ℝ) ≤ x / ((q : ℝ) * m) := (Nat.le_floor_iff (by positivity)).1 hP2
      have hnx : ((q * m * P : ℕ) : ℝ) ≤ x := by
        push_cast
        have := (le_div_iff₀ hmq).1 hPle
        linarith
      show q * m * P ∈ (Finset.filter _ (Finset.Icc 1 ⌊x⌋₊) : Finset ℕ)
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos (Nat.mul_pos hqp.pos (by omega)) (by omega), Nat.le_floor hnx⟩, hn1, hn2, hn3, hn4⟩
    · intro a ha b hb hab
      obtain ⟨m, P⟩ := a
      obtain ⟨m', P'⟩ := b
      rw [Finset.mem_coe, Finset.mem_sigma] at ha hb
      obtain ⟨hmS, hPS⟩ := ha
      obtain ⟨hmS', hPS'⟩ := hb
      have h1 := hmle m hmS
      have h1' := hmle m' hmS'
      simp only [hPset, Finset.mem_filter, Finset.mem_Icc] at hPS hPS'
      obtain ⟨-, hPp, hPsq, -⟩ := hPS
      obtain ⟨-, hPp', hPsq', -⟩ := hPS'
      simp only at hab
      have hqpos' : 0 < q := hqp.pos
      have hmP : m * P = m' * P' := by
        have : q * (m * P) = q * (m' * P') := by
          calc q * (m * P) = q * m * P := by ring
            _ = q * m' * P' := hab
            _ = q * (m' * P') := by ring
        exact Nat.eq_of_mul_eq_mul_left hqpos' this
      have hm'lt : m' < P := by
        have : (m' : ℝ) < P := by linarith [h1'.1, hcubert_lt]
        exact_mod_cast this
      have hPdvd : P ∣ m' * P' := ⟨m, by rw [← hmP]; ring⟩
      have hPP : P = P' := by
        rcases (Nat.Prime.dvd_mul hPp).1 hPdvd with h | h
        · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
        · exact (Nat.prime_dvd_prime_iff_eq hPp hPp').1 h
      subst hPP
      have : m = m' := Nat.eq_of_mul_eq_mul_right hPp.pos hmP
      subst this
      rfl
  have : ((S1set.sigma Pset).card : ℝ) ≤ (V1count x : ℝ) := by exact_mod_cast hV
  rw [← hcardsum] at this
  exact_mod_cast this
