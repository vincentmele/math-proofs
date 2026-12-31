/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.larsen_lemma_6`, Prove2Me theorem be4f5b08-e222-5404-8911-0a5ee327f0b5
  https://prove2.me/theorems/be4f5b08-e222-5404-8911-0a5ee327f0b5
Submission 664f25d6-52e6-4b64-b6c1-d04e44599a26 by vincentmele,
  submitted 2026-12-29 16:51 UTC, accepted 2026-12-29 16:55 UTC.
Statement by vincentmele, published 2026-12-26 21:56 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 16:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_6`;
  13 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246l_l6region
import Theorems.Thm_LarsenShiftedCarmichael_p246l_l6unique
import Theorems.Thm_SWPort_Davenport_siegel_zero

open LarsenShiftedCarmichael

namespace L6Aux

open Real Finset Filter

/-- The sum over `n < N` is the sum over `1 ≤ n ≤ ⌊X⌋` for `N = ⌊X⌋ + 1`. -/
private lemma psiChar_eq_range {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) :
    psiChar χ X = ∑ n ∈ Finset.range (⌊X⌋₊ + 1),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) := by
  unfold psiChar
  have : Finset.range (⌊X⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊X⌋₊) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [this, Finset.sum_insert (by simp)]
  simp

/-- The exponent of the weight: for `X' ≥ √x`, `1 / X' ≤ exp (-(log x)/2)`. -/
private lemma inv_le_exp_neg_half {x X' : ℝ} (hx : 1 ≤ x) (hX : Real.sqrt x ≤ X') :
    1 / X' ≤ Real.exp (-(Real.log x) / 2) := by
  have hxpos : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [← Real.log_sqrt hxpos.le, Real.exp_log hs]
  have : Real.exp (-(Real.log x) / 2) = 1 / Real.sqrt x := by
    rw [hsq, one_div, ← Real.exp_neg]; congr 1; ring
  rw [this]
  exact one_div_le_one_div_of_le hs hX

/-- The per-term bound, away from the exceptional zero. -/
private lemma term_bound {c₁ c₂ C c c3 c' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC : 0 < C)
    (hc : 0 < c) (hcc₂ : c ≤ c₂ / 2) (hc3 : 0 < c3)
    (hb : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ), 2 ≤ N →
        (q : ℝ) ≤ Real.exp (c₂ * Real.sqrt (Real.log N)) → ∀ T : ℝ,
        (∀ β : ℝ, 1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ T) →
          ‖(∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) -
              (if χ = 1 then (N : ℂ) else 0)‖
            ≤ C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) + 4 * (N : ℝ) ^ T)
    {x : ℝ} (hx : 1 ≤ x) (hr1 : 1 ≤ Real.sqrt (Real.log x))
    {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ Real.exp (c * Real.sqrt (Real.log x)))
    (χ : DirichletCharacter ℂ q)
    (hT : ∀ β : ℝ, 1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
      DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ 1 - c3 / Real.sqrt (Real.log x))
    {X' : ℝ} (hX : Real.sqrt x ≤ X') :
    1 / X' * ‖psiPrime χ X'‖ ≤
      (2 * C + 9) * Real.exp (-(min (c₁ / 2) (min (c3 / 2) (1 / 2))) * Real.sqrt (Real.log x)) := by
  classical
  set L := Real.log x with hL
  set r := Real.sqrt L with hr
  have hxpos : 0 < x := by linarith
  have hr0 : 0 < r := by linarith
  have hLr : L = r ^ 2 := (Real.sq_sqrt (Real.log_nonneg hx)).symm
  have hL0 : 0 ≤ L := by rw [hLr]; positivity
  have hsx1 : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx
  have hX1 : 1 ≤ X' := hsx1.trans hX
  have hX0 : 0 < X' := by linarith
  set N : ℕ := ⌊X'⌋₊ + 1 with hN
  have hNup : X' < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one X'
  have hNle : (N : ℝ) ≤ X' + 1 := by rw [hN]; push_cast; linarith [Nat.floor_le hX0.le]
  have hN2 : 2 ≤ N := by
    have : 1 ≤ ⌊X'⌋₊ := Nat.le_floor (by simpa using hX1)
    omega
  have hNpos : (0 : ℝ) < N := by linarith
  have hNX : (N : ℝ) ≤ 2 * X' := by linarith
  have hlogN : L / 2 ≤ Real.log N := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.log N :=
      Real.log_le_log (Real.sqrt_pos.2 hxpos) (hX.trans hNup.le)
    rw [Real.log_sqrt hxpos.le] at h1; exact h1
  have hsqN : r / 2 ≤ Real.sqrt (Real.log N) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  set c4 : ℝ := min (c₁ / 2) (min (c3 / 2) (1 / 2)) with hc4
  have hc4a : c4 ≤ c₁ / 2 := min_le_left _ _
  have hc4b : c4 ≤ c3 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc4c : c4 ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hq' : (q : ℝ) ≤ Real.exp (c₂ * Real.sqrt (Real.log N)) := by
    refine hq.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  have hT' : ∀ β : ℝ, 1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
      DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ 1 - c3 / r := hT
  have hbN := hb q χ N hN2 hq' _ hT'
  -- ψ' versus the sum over n < N
  have hdecomp : psiPrime χ X' =
      ((∑ n ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) -
        (if χ = 1 then (N : ℂ) else 0)) + (if χ = 1 then ((N : ℂ) - (X' : ℂ)) else 0) := by
    unfold psiPrime
    rw [psiChar_eq_range]
    split_ifs <;> ring
  have hgap : ‖(if χ = 1 then ((N : ℂ) - (X' : ℂ)) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    · simp
  have hpsi : ‖psiPrime χ X'‖ ≤
      C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) + 4 * (N : ℝ) ^ (1 - c3 / r) + 1 := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (by linarith)
  -- the three pieces, divided by X'
  have hE4 : ∀ a : ℝ, 0 ≤ a → c4 ≤ a → Real.exp (-a * r) ≤ Real.exp (-c4 * r) := by
    intro a _ ha
    exact Real.exp_le_exp.2 (by nlinarith)
  have h1 : C * N * Real.exp (-c₁ * Real.sqrt (Real.log N)) ≤ 2 * C * X' * Real.exp (-c4 * r) := by
    have e1 : Real.exp (-c₁ * Real.sqrt (Real.log N)) ≤ Real.exp (-c4 * r) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc C * N * Real.exp (-c₁ * Real.sqrt (Real.log N))
        ≤ C * (2 * X') * Real.exp (-c4 * r) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hNX hC.le) e1 (Real.exp_pos _).le
          positivity
      _ = 2 * C * X' * Real.exp (-c4 * r) := by ring
  have h2 : 4 * (N : ℝ) ^ (1 - c3 / r) ≤ 8 * X' * Real.exp (-c4 * r) := by
    have hNT : (N : ℝ) ^ (1 - c3 / r) = N * Real.exp (-(c3 / r) * Real.log N) := by
      rw [Real.rpow_def_of_pos hNpos, show Real.log N * (1 - c3 / r) =
        Real.log N + (-(c3 / r) * Real.log N) by ring, Real.exp_add, Real.exp_log hNpos]
    have e2 : Real.exp (-(c3 / r) * Real.log N) ≤ Real.exp (-c4 * r) := by
      apply Real.exp_le_exp.2
      have : c3 / r * (L / 2) ≤ c3 / r * Real.log N :=
        mul_le_mul_of_nonneg_left hlogN (by positivity)
      have h3 : c3 / r * (L / 2) = c3 * r / 2 := by rw [hLr]; field_simp
      nlinarith
    rw [hNT]
    calc 4 * ((N : ℝ) * Real.exp (-(c3 / r) * Real.log N)) ≤ 4 * ((2 * X') * Real.exp (-c4 * r)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hNX e2 (Real.exp_pos _).le (by positivity)
      _ = 8 * X' * Real.exp (-c4 * r) := by ring
  have h3 : (1 : ℝ) ≤ X' * Real.exp (-c4 * r) := by
    have hw := inv_le_exp_neg_half hx hX
    have : Real.exp (-L / 2) ≤ Real.exp (-c4 * r) := by
      apply Real.exp_le_exp.2
      nlinarith
    have h4 : 1 / X' ≤ Real.exp (-c4 * r) := hw.trans this
    rw [div_le_iff₀ hX0] at h4
    linarith
  have hfin : ‖psiPrime χ X'‖ ≤ (2 * C + 9) * X' * Real.exp (-c4 * r) := by
    refine hpsi.trans ?_
    linarith
  rw [one_div, inv_mul_le_iff₀ hX0]
  calc ‖psiPrime χ X'‖ ≤ (2 * C + 9) * X' * Real.exp (-c4 * r) := hfin
    _ = X' * ((2 * C + 9) * Real.exp (-c4 * r)) := by ring


/-- `q` is a "close" modulus at scale `r`: a primitive character modulo `q ≤ exp (c r)` with a real
zero in `(1 - c3 / r, 1)`. -/
private def Cl (c c3 r : ℝ) (q : ℕ) : Prop :=
  ∃ (_ : NeZero q), ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ (q : ℝ) ≤ Real.exp (c * r) ∧
    ∃ β : ℝ, 1 - c3 / r < β ∧ β < 1 ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0

private lemma log_q_le {c r : ℝ} {q : ℕ} (hq1 : 1 ≤ q) (hq : (q : ℝ) ≤ Real.exp (c * r)) :
    Real.log q ≤ c * r := by
  have : (0 : ℝ) < q := by exact_mod_cast hq1
  exact (Real.log_le_iff_le_exp this).2 hq

private lemma log_q2_bounds {c r : ℝ} {q : ℕ} (hq1 : 1 ≤ q) (hq : (q : ℝ) ≤ Real.exp (c * r))
    (hlog2 : Real.log 2 ≤ c * r) :
    0 < Real.log ((q : ℝ) * 2) ∧ Real.log ((q : ℝ) * 2) ≤ 2 * (c * r) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  rw [Real.log_mul hq0.ne' (by norm_num)]
  have := log_q_le hq1 hq
  have h0 : 0 ≤ Real.log q := Real.log_nonneg h1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor <;> linarith

private lemma cl_spec {c' c c3 r : ℝ}
    (hquad : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
        1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → χ ≠ 1 ∧ χ.IsQuadratic)
    (hc3 : 0 < c3) (hr : 0 < r) (hlog2 : Real.log 2 ≤ c * r) (hc : 0 < c)
    (h3c : 3 * c * c3 ≤ c') {q : ℕ} (h : Cl c c3 r q) :
    ∃ (_ : NeZero q) (χ : DirichletCharacter ℂ q) (β : ℝ), χ.IsPrimitive ∧ χ ≠ 1 ∧
      χ.IsQuadratic ∧ 1 - c3 / r < β ∧ β < 1 ∧
      DirichletCharacter.LFunction χ (β : ℂ) = 0 ∧ (q : ℝ) ≤ Real.exp (c * r) := by
  obtain ⟨hq, χ, hprim, hqle, β, hb1, hb2, hL⟩ := h
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  obtain ⟨hlp, hlle⟩ := log_q2_bounds hq1 hqle hlog2
  have hreg : 1 - c' / Real.log ((q : ℝ) * 2) ≤ β := by
    have : c3 / r ≤ c' / Real.log ((q : ℝ) * 2) := by
      rw [div_le_div_iff₀ hr hlp]
      nlinarith [mul_pos hc hc3, mul_pos (mul_pos hc hc3) hr]
    linarith
  obtain ⟨h1, h2⟩ := hquad q χ β hreg hb2 hL
  exact ⟨hq, χ, β, hprim, h1, h2, hb1, hb2, hL, hqle⟩

private lemma cl_unique {c' c5 K c c3 r : ℝ}
    (hquad : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
        1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → χ ≠ 1 ∧ χ.IsQuadratic)
    (huniq : ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
        (χ' : DirichletCharacter ℂ q'), χ.IsPrimitive → χ'.IsPrimitive → χ ≠ 1 → χ' ≠ 1 →
        ∀ β β' : ℝ, DirichletCharacter.LFunction χ (β : ℂ) = 0 →
          DirichletCharacter.LFunction χ' (β' : ℂ) = 0 →
          1 - c5 / (Real.log ((q : ℝ) * q') + K) ≤ β →
          1 - c5 / (Real.log ((q : ℝ) * q') + K) ≤ β' → q = q')
    (hc3 : 0 < c3) (hr : 0 < r) (hlog2 : Real.log 2 ≤ c * r) (hc : 0 < c)
    (hK : K ≤ c * r) (hK0 : 0 ≤ K)
    (h3c : 3 * c * c3 ≤ c') (h3c5 : 3 * c * c3 ≤ c5) {q q' : ℕ} (h : Cl c c3 r q)
    (h' : Cl c c3 r q') : q = q' := by
  by_cases hqq : q = q'
  · exact hqq
  obtain ⟨hn, χ, β, hprim, hne, -, hb1, hb2, hL, hqle⟩ := cl_spec hquad hc3 hr hlog2 hc h3c h
  obtain ⟨hn', χ', β', hprim', hne', -, hb1', hb2', hL', hqle'⟩ :=
    cl_spec hquad hc3 hr hlog2 hc h3c h'
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hq1' : 1 ≤ q' := Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hlq := log_q_le hq1 hqle
  have hlq' := log_q_le hq1' hqle'
  have hprod : (2 : ℝ) ≤ (q : ℝ) * q' := by
    have : 2 ≤ q * q' := by
      rcases Nat.lt_or_gt_of_ne hqq with h | h <;> nlinarith
    exact_mod_cast this
  have hlpos : 0 < Real.log ((q : ℝ) * q') := Real.log_pos (by linarith)
  rw [Real.log_mul hq0.ne' hq0'.ne'] at hlpos
  have hD : 0 < Real.log q + Real.log q' + K := by linarith
  have hDle : Real.log q + Real.log q' + K ≤ 3 * (c * r) := by linarith
  have hbig : c3 / r ≤ c5 / (Real.log q + Real.log q' + K) := by
    rw [div_le_div_iff₀ hr hD]
    nlinarith [mul_pos hc hc3, mul_pos (mul_pos hc hc3) hr, mul_pos hc3 hr]
  refine huniq q q' χ χ' hprim hprim' hne hne' β β' hL hL' ?_ ?_
  · rw [Real.log_mul hq0.ne' hq0'.ne']; linarith
  · rw [Real.log_mul hq0.ne' hq0'.ne']; linarith

private lemma cl_growth {c' c c3 : ℝ}
    (hquad : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
        1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 → χ ≠ 1 ∧ χ.IsQuadratic)
    (hc3 : 0 < c3) (hc : 0 < c) (h3c : 3 * c * c3 ≤ c') {A' : ℝ} (hA : 0 < A') :
    ∃ R0 : ℝ, ∀ r : ℝ, ∀ q : ℕ, R0 ≤ r → Real.log 2 ≤ c * r → Cl c c3 r q →
      (r ^ 2) ^ A' < q := by
  obtain ⟨CS, hCS, hS⟩ := SWPort.Davenport.siegel_zero (1 / (4 * A')) (by positivity)
  set k : ℝ := CS / c3 with hk
  have hkpos : 0 < k := by positivity
  refine ⟨max 1 (1 / k ^ 2), fun r q hR hlog2 hcl => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hR
  have hr : 0 < r := by linarith
  have hrk : 1 / k ^ 2 ≤ r := (le_max_right _ _).trans hR
  obtain ⟨hn, χ, β, hprim, hne, hquadχ, hb1, hb2, hL, hqle⟩ :=
    cl_spec hquad hc3 hr hlog2 hc h3c hcl
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  set ε : ℝ := 1 / (4 * A') with hε
  have hεpos : 0 < ε := by positivity
  have hβ : β ≤ 1 - CS * (q : ℝ) ^ (-ε) := by
    by_contra hcon
    exact hS q χ hquadχ hne hprim β (not_le.1 hcon) hL
  have h1 : CS * (q : ℝ) ^ (-ε) < c3 / r := by linarith
  have hqe : 0 < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hq0 _
  have h2 : CS * r < c3 * (q : ℝ) ^ ε := by
    rw [Real.rpow_neg hq0.le] at h1
    rw [← div_eq_mul_inv, div_lt_div_iff₀ hqe hr] at h1
    linarith
  set u : ℝ := k * r with hu
  have hu1 : u < (q : ℝ) ^ ε := by
    rw [hu, hk, div_mul_eq_mul_div, div_lt_iff₀ hc3]; linarith
  have hupos : 0 < u := by positivity
  have hu2 : r ≤ u ^ 2 := by
    have : 1 ≤ k ^ 2 * r := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < k ^ 2)).1 hrk
      linarith
    nlinarith
  have hu4 : r ^ 2 ≤ u ^ 4 := by nlinarith
  have hpow : (q : ℝ) = ((q : ℝ) ^ ε) ^ (4 * A') := by
    rw [← Real.rpow_mul hq0.le]
    have : ε * (4 * A') = 1 := by rw [hε]; field_simp
    rw [this, Real.rpow_one]
  have hc1 : u ^ (4 * A') < ((q : ℝ) ^ ε) ^ (4 * A') :=
    Real.rpow_lt_rpow hupos.le hu1 (by positivity)
  have hc2 : (r ^ 2) ^ A' ≤ u ^ (4 * A') := by
    have : u ^ (4 * A') = (u ^ 4) ^ A' := by
      rw [show (4 : ℝ) * A' = ((4 : ℕ) : ℝ) * A' by norm_num, Real.rpow_mul hupos.le,
        Real.rpow_natCast]
    rw [this]
    exact Real.rpow_le_rpow (by positivity) hu4 hA.le
  rw [hpow]
  exact lt_of_le_of_lt hc2 hc1


open Classical in
/-- The modulus `s x`: the unique close modulus at scale `√(log x)` if there is one (for `x ≥ x₀`),
else `x + 1`; and `1` below `x₀`. -/
private noncomputable def sdef (c c3 : ℝ) (x₀ x : ℕ) : ℕ :=
  if x₀ ≤ x then
    (if h : ∃ q, Cl c c3 (Real.sqrt (Real.log x)) q then Classical.choose h else x + 1)
  else 1

open Classical in
private lemma sdef_of_le {c c3 : ℝ} {x₀ x : ℕ} (hx : x₀ ≤ x) :
    sdef c c3 x₀ x =
      (if h : ∃ q, Cl c c3 (Real.sqrt (Real.log x)) q then Classical.choose h else x + 1) := by
  unfold sdef; rw [if_pos hx]

private lemma sdef_of_lt {c c3 : ℝ} {x₀ x : ℕ} (hx : ¬ x₀ ≤ x) : sdef c c3 x₀ x = 1 := by
  unfold sdef; rw [if_neg hx]

private lemma eventually_sqrt_log_ge (R : ℝ) :
    ∀ᶠ x : ℕ in atTop, Real.exp (R ^ 2) ≤ (x : ℝ) ∧ R ≤ Real.sqrt (Real.log x) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (R ^ 2))
  filter_upwards [Filter.eventually_ge_atTop n] with x hx
  have h1 : Real.exp (R ^ 2) ≤ x := hn.trans (by exact_mod_cast hx)
  refine ⟨h1, ?_⟩
  have h2 : R ^ 2 ≤ Real.log x := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).2 h1
  exact Real.le_sqrt_of_sq_le h2

end L6Aux

open L6Aux

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_larsen_lemma_6 :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℕ → ℕ,
      (∀ A : ℝ, ∀ᶠ x : ℕ in Filter.atTop, Real.log x ^ A < (s x : ℝ)) ∧
      ∀ x : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log x))) (Real.sqrt x) x (s x)
          (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log x)) := by
  classical
  obtain ⟨c', c₁, c₂, C, hc'p, hc₁, hc₂, hC, hquad, hb⟩ :=
    LarsenShiftedCarmichael.p246l_l6region
  obtain ⟨c5, K, hc5, hK0, huniq⟩ := LarsenShiftedCarmichael.p246l_l6unique
  set m : ℝ := min c' c5 with hm
  have hmpos : 0 < m := lt_min hc'p hc5
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hmpos
  obtain ⟨c, hcpos, hcc₂, hc8, hcc₁, hcm⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₂ / 2 ∧ c ≤ 1 / 8 ∧
      c ≤ c₁ / 8 ∧ 8 * c ≤ Real.sqrt m := by
    refine ⟨min (min (c₂ / 2) (c₁ / 8)) (min (1 / 8) (Real.sqrt m / 8)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have := (min_le_right (min (c₂ / 2) (c₁ / 8)) _).trans
        (min_le_right (1 / 8 : ℝ) (Real.sqrt m / 8))
      linarith
  set c3 : ℝ := m / (3 * c) with hc3def
  have hc3 : 0 < c3 := by positivity
  have h3cm : 3 * c * c3 = m := by rw [hc3def]; field_simp
  have h3c : 3 * c * c3 ≤ c' := by rw [h3cm]; exact min_le_left _ _
  have h3c5 : 3 * c * c3 ≤ c5 := by rw [h3cm]; exact min_le_right _ _
  set c4 : ℝ := min (c₁ / 2) (min (c3 / 2) (1 / 2)) with hc4
  have h18 : 18 * c ^ 2 < m := by
    have h1 : (8 * c) ^ 2 ≤ m := by
      have := pow_le_pow_left₀ (by positivity) hcm 2
      rwa [Real.sq_sqrt hmpos.le] at this
    nlinarith
  have hγ : 0 < c4 - 3 * c := by
    have : 3 * c < c4 := by
      refine lt_min (by linarith) (lt_min ?_ (by linarith))
      rw [hc3def, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    linarith
  set γ : ℝ := c4 - 3 * c with hγdef
  have hC9 : 1 ≤ 2 * C + 9 := by linarith
  set R : ℝ := max (max 1 (Real.log 2 / c)) (max (K / c) (Real.log (2 * C + 9) / γ)) with hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (eventually_sqrt_log_ge R)
  -- facts valid for `r ≥ R`
  have hRfacts : ∀ r : ℝ, R ≤ r → 1 ≤ r ∧ Real.log 2 ≤ c * r ∧ K ≤ c * r ∧
      (2 * C + 9) * Real.exp (-γ * r) ≤ 1 := by
    intro r hr
    have h1 : 1 ≤ r := hR1.trans hr
    refine ⟨h1, ?_, ?_, ?_⟩
    · have : Real.log 2 / c ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
      rwa [div_le_iff₀ hcpos, mul_comm] at this
    · have : K / c ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
      rwa [div_le_iff₀ hcpos, mul_comm] at this
    · have : Real.log (2 * C + 9) / γ ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
      rw [div_le_iff₀ hγ] at this
      have h2 : Real.exp (-γ * r) ≤ (2 * C + 9)⁻¹ := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < 2 * C + 9), ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by linarith)
      calc (2 * C + 9) * Real.exp (-γ * r) ≤ (2 * C + 9) * (2 * C + 9)⁻¹ :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = 1 := mul_inv_cancel₀ (by linarith)
  refine ⟨c, hcpos, sdef c c3 x₀, ?_, ?_⟩
  · -- growth
    intro A
    have hA' : 0 < max A 1 := lt_max_of_lt_right one_pos
    obtain ⟨R0, hR0⟩ := cl_growth hquad hc3 hcpos h3c hA'
    have hlit := (isLittleO_log_rpow_rpow_atTop (max A 1) (s := 1) one_pos).bound one_pos
    have hlitN := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hlit
    filter_upwards [Filter.eventually_ge_atTop x₀, eventually_sqrt_log_ge (max R R0), hlitN]
      with x hx hxr hxl
    have hxR := hx₀ x hx
    obtain ⟨hr1, hlog2, -, -⟩ := hRfacts _ hxR.2
    have hrR0 : R0 ≤ Real.sqrt (Real.log x) := (le_max_right _ _).trans hxr.2
    have hL1 : 1 ≤ Real.log x := by
      have := Real.sq_sqrt (Real.log_nonneg (by
        have := hxR.1; have := Real.one_le_exp (sq_nonneg R)
        linarith : (1 : ℝ) ≤ x))
      nlinarith
    have hA'le : Real.log x ^ A ≤ Real.log x ^ (max A 1) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    rw [sdef_of_le hx]
    split_ifs with hex
    · have hcl := Classical.choose_spec hex
      have := hR0 _ _ hrR0 hlog2 hcl
      rw [Real.sq_sqrt (by linarith)] at this
      exact lt_of_le_of_lt hA'le this
    · push_cast
      have hxx : (1 : ℝ) ≤ x := by
        have := hxR.1; have := Real.one_le_exp (sq_nonneg R); linarith
      have h1 : Real.log x ^ (max A 1) ≤ x := by
        have := hxl
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul,
          Real.rpow_one, Real.norm_of_nonneg (by linarith)] at this
        exact this
      linarith
  · intro x
    by_cases hx : x₀ ≤ x
    swap
    · unfold vaughanSum
      rw [sdef_of_lt hx]
      have : ∀ q ∈ (Finset.Icc 1 ⌊Real.exp (c * Real.sqrt (Real.log x))⌋₊).filter
          (fun q => ¬ (1 : ℕ) ∣ q), (0 : ℝ) = 0 := fun _ _ => rfl
      rw [Finset.sum_eq_zero (fun q hq => by simp at hq)]
      positivity
    have hxR := hx₀ x hx
    obtain ⟨hr1, hlog2, hKr, hfin⟩ := hRfacts _ hxR.2
    have hxx : (1 : ℝ) ≤ x := by
      have := hxR.1; have := Real.one_le_exp (sq_nonneg R); linarith
    set r : ℝ := Real.sqrt (Real.log x) with hr
    have hr0 : 0 < r := by linarith
    set Q : ℝ := Real.exp (c * r) with hQ
    have hQpos : 0 < Q := Real.exp_pos _
    set M : ℝ := (2 * C + 9) * Real.exp (-c4 * r) with hM
    have hM0 : 0 ≤ M := by positivity
    set Kq : ℕ := ⌊Q⌋₊ with hKq
    have hKle : (Kq : ℝ) ≤ Q := Nat.floor_le hQpos.le
    have hmem : ∀ q ∈ (Finset.Icc 1 Kq).filter (fun q => ¬ sdef c c3 x₀ x ∣ q),
        1 ≤ q ∧ (q : ℝ) ≤ Q ∧ ¬ Cl c c3 r q := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨hq1, hqK⟩, hnd⟩ := hq
      refine ⟨hq1, (Nat.cast_le.2 hqK).trans hKle, fun hcl => hnd ?_⟩
      have hex : ∃ q, Cl c c3 r q := ⟨q, hcl⟩
      have hs : sdef c c3 x₀ x = Classical.choose hex := by
        rw [sdef_of_le hx, dif_pos hex]
      rw [hs]
      have := cl_unique hquad huniq hc3 hr0 hlog2 hcpos hKr hK0 h3c h3c5 hcl
        (Classical.choose_spec hex)
      rw [this]
    unfold vaughanSum
    have hterm : ∀ q ∈ (Finset.Icc 1 ⌊Real.exp (c * Real.sqrt (Real.log x))⌋₊).filter
        (fun q => ¬ sdef c c3 x₀ x ∣ q),
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
            ⨆ X' : Set.Icc (Real.sqrt x) (x : ℝ), (fun X' : ℝ => 1 / X') X' * ‖psiPrime χ X'‖
          ≤ q * M := by
      intro q hq
      obtain ⟨hq1, hqQ, hncl⟩ := hmem q hq
      have : NeZero q := ⟨by omega⟩
      have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
      have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive)).card ≤ Nat.totient q := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q).le
      have hinner : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
          (fun χ => χ.IsPrimitive),
          ⨆ X' : Set.Icc (Real.sqrt x) (x : ℝ), (fun X' : ℝ => 1 / X') X' * ‖psiPrime χ X'‖
          ≤ (Nat.totient q : ℝ) * M := by
        calc _ ≤ ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive)).card • M := by
              refine Finset.sum_le_card_nsmul _ _ _ (fun χ hχ => ?_)
              have hprim := (Finset.mem_filter.1 hχ).2
              refine Real.iSup_le (fun X' => ?_) hM0
              have hT : ∀ β : ℝ, 1 - c' / Real.log ((q : ℝ) * 2) ≤ β → β < 1 →
                  DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ 1 - c3 / r := by
                intro β _ hb1 hL
                by_contra hcon
                exact hncl ⟨inferInstance, χ, hprim, hqQ, β, not_le.1 hcon, hb1, hL⟩
              exact term_bound hc₁ hc₂ hC hcpos hcc₂ hc3 hb hxx hr1 hqQ χ hT X'.2.1
          _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter
                (fun χ => χ.IsPrimitive)).card : ℝ) * M := nsmul_eq_mul _ _
          _ ≤ (Nat.totient q : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) hM0
      calc _ ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * ((Nat.totient q : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = q * M := by field_simp
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsum : ∑ q ∈ (Finset.Icc 1 Kq).filter (fun q => ¬ sdef c c3 x₀ x ∣ q), (q : ℝ) * M
        ≤ (Kq : ℝ) * ((Kq : ℝ) * M) := by
      calc ∑ q ∈ (Finset.Icc 1 Kq).filter (fun q => ¬ sdef c c3 x₀ x ∣ q), (q : ℝ) * M
          ≤ ∑ q ∈ (Finset.Icc 1 Kq).filter (fun q => ¬ sdef c c3 x₀ x ∣ q), (Kq : ℝ) * M := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at hq
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hq.1.2) hM0
        _ = (((Finset.Icc 1 Kq).filter (fun q => ¬ sdef c c3 x₀ x ∣ q)).card : ℝ) *
              ((Kq : ℝ) * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Kq : ℝ) * ((Kq : ℝ) * M) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : ((Finset.Icc 1 Kq).filter (fun q => ¬ sdef c c3 x₀ x ∣ q)).card ≤ Kq := by
              refine (Finset.card_filter_le _ _).trans ?_
              simp
            exact_mod_cast this
    refine hsum.trans ?_
    have hKK : (Kq : ℝ) * ((Kq : ℝ) * M) ≤ Q * (Q * M) := by
      have h0 : (0 : ℝ) ≤ Kq := Nat.cast_nonneg Kq
      calc (Kq : ℝ) * ((Kq : ℝ) * M) ≤ Q * ((Kq : ℝ) * M) :=
            mul_le_mul_of_nonneg_right hKle (by positivity)
        _ ≤ Q * (Q * M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKle hM0) hQpos.le
    refine hKK.trans ?_
    rw [le_div_iff₀ hQpos]
    have hexp : Q * (Q * M) * Q = (2 * C + 9) * Real.exp (-γ * r) := by
      rw [hQ, hM]
      have : Real.exp (c * r) * (Real.exp (c * r) * ((2 * C + 9) * Real.exp (-c4 * r))) *
          Real.exp (c * r) = (2 * C + 9) * (Real.exp (c * r) * Real.exp (c * r) *
            Real.exp (c * r) * Real.exp (-c4 * r)) := by ring
      rw [this, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [hγdef]; ring
    rw [hexp]
    exact hfin
