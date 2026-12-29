/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217e_theta_ge`, Prove2Me theorem f963fee2-0959-5642-80bc-f6b1fcd20b8a
  https://prove2.me/theorems/f963fee2-0959-5642-80bc-f6b1fcd20b8a
Submission 069de847-72e3-4cd2-8cef-ed35ad3469e1 by vincentmele,
  submitted 2026-12-25 04:44 UTC, accepted 2026-12-25 04:45 UTC.
Statement by vincentmele, published 2026-12-25 04:39 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:45 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217e_theta_ge`;
  10 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib

open Finset

private lemma p217e_theta_ge_log_le_half (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h := Real.log_le_sub_one_of_pos (x := x / 2) (by positivity)
  rw [Real.log_div hx.ne' two_ne_zero] at h
  have := Real.log_two_lt_d9
  linarith

private lemma p217e_theta_ge_log_mul_sqrt (p : ℝ) (hp : 1 < p) : Real.log p * √p ≤ p := by
  have hs : 0 < √p := Real.sqrt_pos.2 (by linarith)
  have h := p217e_theta_ge_log_le_half (√p) hs
  rw [Real.log_sqrt (by linarith)] at h
  have h2 : Real.log p ≤ √p := by linarith
  calc Real.log p * √p ≤ √p * √p := mul_le_mul_of_nonneg_right h2 hs.le
    _ = p := Real.mul_self_sqrt (by linarith)

private lemma p217e_theta_ge_log_four : Real.log 4 < 3 / 2 := by
  have : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [this, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

/-- Chebyshev's upper bound in the form `(i+1) log p_i ≤ 4 p_i`. -/
private lemma p217e_theta_ge_key (i : ℕ) :
    ((i : ℝ) + 1) * Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) ≤
      4 * ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  have hq2 : i + 2 ≤ Nat.nth Nat.Prime i := Nat.add_two_le_nth_prime i
  have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
  have h1 : Nat.primeCounting' (Nat.nth Nat.Prime i) = i := Nat.primeCounting'_nth_eq i
  have hπ : Nat.primeCounting (Nat.nth Nat.Prime i) = i + 1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    unfold Nat.primeCounting' at h1 ⊢
    rw [Nat.count_succ, h1, if_pos hp]
  generalize Nat.nth Nat.Prime i = q at hq2 hπ
  have hqr : (i : ℝ) + 2 ≤ q := by exact_mod_cast hq2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hq1 : (1 : ℝ) < q := by linarith
  have hC := Chebyshev.pi_le_log4_mul_div hq1
  rw [Nat.floor_natCast, hπ] at hC
  push_cast at hC
  have hL : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hsq : Real.log (√(q : ℝ)) = Real.log q / 2 := Real.log_sqrt (by linarith)
  rw [hsq] at hC
  have h3 : ((i : ℝ) + 1 - √(q : ℝ)) * Real.log q ≤ 2 * Real.log 4 * q := by
    have : (i : ℝ) + 1 - √(q : ℝ) ≤ 2 * Real.log 4 * q / Real.log q := by
      have e : Real.log 4 * q / (Real.log q / 2) = 2 * Real.log 4 * q / Real.log q := by
        field_simp
      linarith
    rwa [le_div_iff₀ hL] at this
  have h4 := p217e_theta_ge_log_mul_sqrt (q : ℝ) hq1
  have h5 := p217e_theta_ge_log_four
  have h6 : Real.log 4 * q ≤ 3 / 2 * q := mul_le_mul_of_nonneg_right h5.le (by linarith)
  nlinarith

private lemma p217e_theta_ge_log_key (i : ℕ) :
    Real.log ((i : ℝ) + 1) + Real.log (Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ)) ≤
      Real.log 4 + Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  have hq2 : i + 2 ≤ Nat.nth Nat.Prime i := Nat.add_two_le_nth_prime i
  have hk := p217e_theta_ge_key i
  generalize Nat.nth Nat.Prime i = q at hq2 hk
  have hqr : (i : ℝ) + 2 ≤ q := by exact_mod_cast hq2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hL : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hq0 : (0 : ℝ) < q := by linarith
  have h := Real.log_le_log (by positivity) hk
  rw [Real.log_mul (by positivity) hL.ne', Real.log_mul (by norm_num) hq0.ne'] at h
  exact h

/-- Lower bound for `log p_i` from `y ≤ i + 1`. -/
private lemma p217e_theta_ge_term (i : ℕ) (y : ℝ) (hy : 1 < y) (hyi : y ≤ (i : ℝ) + 1) :
    Real.log ((i : ℝ) + 1) + Real.log (Real.log y) - Real.log 4 ≤
      Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  have hk := p217e_theta_ge_log_key i
  have hq2 : i + 2 ≤ Nat.nth Nat.Prime i := Nat.add_two_le_nth_prime i
  generalize Nat.nth Nat.Prime i = q at hq2 hk
  have hqr : (i : ℝ) + 2 ≤ q := by exact_mod_cast hq2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hly : 0 < Real.log y := Real.log_pos hy
  have h1 : Real.log y ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (Real.log y) ≤ Real.log (Real.log (q : ℝ)) :=
    Real.log_le_log hly h1
  linarith

private lemma p217e_theta_ge_term0 (i : ℕ) :
    Real.log ((i : ℝ) + 1) ≤ Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  have hq2 : i + 2 ≤ Nat.nth Nat.Prime i := Nat.add_two_le_nth_prime i
  have hqr : (i : ℝ) + 2 ≤ ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by exact_mod_cast hq2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact Real.log_le_log (by linarith) (by linarith)

private lemma p217e_theta_ge_sum_log (R : ℕ) :
    ∑ i ∈ range R, Real.log ((i : ℝ) + 1) = Real.log (R.factorial : ℝ) := by
  induction R with
  | zero => simp
  | succ n ih =>
    have hf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul hn.ne' hf.ne']
    ring

private lemma p217e_theta_ge_stirling (R : ℕ) (hR : 1 ≤ R) :
    (R : ℝ) * Real.log R - R ≤ Real.log (R.factorial : ℝ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hf : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos R)
  have h := Real.pow_div_factorial_le_exp (R : ℝ) hR0.le R
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

private theorem p217e_theta_ge_main (δ : ℝ) (hδ : 0 < δ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) * Real.log R + (1 - δ) * R * Real.log (Real.log R) ≤
        ∑ i ∈ Finset.range R, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by
  have hL : Filter.Tendsto (fun R : ℕ => Real.log (R : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Filter.Tendsto (fun R : ℕ => Real.log (Real.log (R : ℝ))) Filter.atTop
      Filter.atTop := Real.tendsto_log_atTop.comp hL
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.1
    ((hL.eventually_ge_atTop (4 / δ)).and
      ((hLL.eventually_ge_atTop (max 3 (8 / δ))).and (Filter.eventually_ge_atTop 2)))
  refine ⟨R0, fun R hR => ?_⟩
  obtain ⟨hL4, hℓ, hR2⟩ := hR0 R hR
  have hℓ3 : 3 ≤ Real.log (Real.log (R : ℝ)) := le_trans (le_max_left _ _) hℓ
  have hℓ8 : 8 / δ ≤ Real.log (Real.log (R : ℝ)) := le_trans (le_max_right _ _) hℓ
  have h4δ : 0 < 4 / δ := by positivity
  generalize hRr : (R : ℝ) = Rr at hL4 hℓ3 hℓ8 hℓ ⊢
  generalize hLd : Real.log Rr = L at hL4 hℓ3 hℓ8 hℓ ⊢
  generalize hℓd : Real.log L = ℓ at hℓ3 hℓ8 hℓ ⊢
  have hLpos : 0 < L := lt_of_lt_of_le h4δ hL4
  have hRr2 : (2 : ℝ) ≤ Rr := by rw [← hRr]; exact_mod_cast hR2
  have hRpos : 0 < Rr := by linarith
  have hℓL : ℓ ≤ L / 2 := by rw [← hℓd]; exact p217e_theta_ge_log_le_half L hLpos
  have hL6 : 6 ≤ L := by linarith
  have hLR : L < Rr := by
    have := Real.log_le_sub_one_of_pos hRpos
    rw [hLd] at this; linarith
  -- T = R / log R
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Rr / L := ⟨_, rfl⟩
  have hTL : T * L = Rr := by rw [hT]; field_simp
  have hT1 : 1 < T := by
    rw [hT, lt_div_iff₀ hLpos]; linarith
  have hTR : T ≤ Rr := by nlinarith
  have hlogT : Real.log T = L - ℓ := by
    rw [hT, Real.log_div hRpos.ne' hLpos.ne', hLd, hℓd]
  have hlogT2 : L / 2 ≤ Real.log T := by rw [hlogT]; linarith
  have hloglogT : ℓ - Real.log 2 ≤ Real.log (Real.log T) := by
    have := Real.log_le_log (by linarith) hlogT2
    rw [Real.log_div hLpos.ne' two_ne_zero, hℓd] at this
    exact this
  have hlog8 : Real.log 4 + Real.log 2 < 3 := by
    have h5 := p217e_theta_ge_log_four
    linarith [Real.log_two_lt_d9]
  -- the integer m = ⌈T⌉
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈T⌉₊ := ⟨_, rfl⟩
  have hmT : T ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil T
  have hmT1 : (m : ℝ) < T + 1 := by rw [hm]; exact Nat.ceil_lt_add_one (by linarith)
  have hmR : m ≤ R := by
    rw [hm, Nat.ceil_le, hRr]; exact hTR
  -- termwise bounds
  have hb : ∀ i ∈ Ico m R, Real.log ((i : ℝ) + 1) + (ℓ - 3) ≤
      Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := by
    intro i hi
    have hmi : m ≤ i := (mem_Ico.1 hi).1
    have hmi' : (m : ℝ) ≤ i := by exact_mod_cast hmi
    have := p217e_theta_ge_term i T hT1 (by linarith)
    linarith
  have hsplit : ∑ i ∈ range m, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) +
      ∑ i ∈ Ico m R, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) =
      ∑ i ∈ range R, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) :=
    sum_range_add_sum_Ico (fun i => Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ)) hmR
  have hsplit0 : ∑ i ∈ range m, Real.log ((i : ℝ) + 1) + ∑ i ∈ Ico m R, Real.log ((i : ℝ) + 1) =
      ∑ i ∈ range R, Real.log ((i : ℝ) + 1) :=
    sum_range_add_sum_Ico (fun i : ℕ => Real.log ((i : ℝ) + 1)) hmR
  have hlo1 : ∑ i ∈ range m, Real.log ((i : ℝ) + 1) ≤
      ∑ i ∈ range m, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) :=
    sum_le_sum fun i _ => p217e_theta_ge_term0 i
  have hlo2 : ∑ i ∈ Ico m R, (Real.log ((i : ℝ) + 1) + (ℓ - 3)) ≤
      ∑ i ∈ Ico m R, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := sum_le_sum hb
  rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmR] at hlo2
  have hfac := p217e_theta_ge_sum_log R
  have hst := p217e_theta_ge_stirling R (by omega)
  rw [hRr, hLd] at hst
  rw [hRr] at hlo2
  have hg : 0 ≤ ℓ - 3 := by linarith
  have hcnt : (Rr - T - 1) * (ℓ - 3) ≤ (Rr - m) * (ℓ - 3) := by
    apply mul_le_mul_of_nonneg_right _ hg
    linarith
  -- arithmetic
  have hLd4 : 4 ≤ L * δ := by
    have := (div_le_iff₀ hδ).1 hL4
    linarith
  have hδℓ : 8 ≤ δ * ℓ := by
    have := (div_le_iff₀ hδ).1 hℓ8
    linarith
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hTd : 4 * T ≤ δ * Rr := by
    have h := mul_le_mul_of_nonneg_left hLd4 hT0.le
    rw [← hTL]
    linarith
  have e1 : (T + 1) * (ℓ - 3) ≤ 2 * T * ℓ := by
    have h := mul_le_mul_of_nonneg_right hT1.le hℓ0
    linarith
  have e2 : 2 * T * ℓ ≤ (δ * Rr / 2) * ℓ :=
    mul_le_mul_of_nonneg_right (by linarith) hℓ0
  have e3 : 4 * Rr ≤ (δ * Rr / 2) * ℓ := by
    have h := mul_le_mul_of_nonneg_left hδℓ hRpos.le
    linarith
  linarith

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217e_theta_ge (δ : ℝ) (hδ : 0 < δ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) * Real.log R + (1 - δ) * R * Real.log (Real.log R) ≤
        ∑ i ∈ Finset.range R, Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) :=
  p217e_theta_ge_main δ hδ
