/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244g_glue_poly`, Prove2Me theorem 21e5217c-9c0d-5731-b40f-d54695f40c6e
  https://prove2.me/theorems/21e5217c-9c0d-5731-b40f-d54695f40c6e
Submission 56567eee-9107-4a45-8b98-a05a6a4529f8 by vincentmele,
  submitted 2026-12-27 13:59 UTC, accepted 2026-12-27 14:05 UTC.
Statement by vincentmele, published 2026-12-27 13:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 14:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244g_glue_poly`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244g_asym
import Theorems.Thm_GP2aLowerHalf_p244g_count
import Theorems.Thm_GP2aLowerHalf_p244g_ctrl_polylog
import Theorems.Thm_GP2aLowerHalf_p244g_final

open GP2aLowerHalf

private lemma flat_le (k : ℕ) (x β : ℝ) : carmichaelCountFlat k x β ≤ carmichaelCount k x := by
  unfold carmichaelCountFlat carmichaelCount
  have hfin : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x}.Finite :=
    (Set.finite_Iic ⌊x⌋₊).subset fun n hn => Set.mem_Iic.2 (Nat.le_floor hn.2.2)
  have hsub : {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x ∧
      (carmLambda n : ℝ) ≤ x ^ β} ⊆
      {n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ n.primeFactors.card = k ∧ (n : ℝ) ≤ x} :=
    fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩
  exact_mod_cast Set.ncard_le_ncard hsub hfin

private lemma log_lcmUpTo_le (y : ℝ) (hy : 0 ≤ y) : Real.log (lcmUpTo y : ℝ) ≤ 6 * y := by
  unfold lcmUpTo
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h1 := Chebyshev.psi_le_const_mul_self (x := (⌊y⌋₊ : ℝ)) (Nat.cast_nonneg _)
  have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h3 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    have h4 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_gt_d9
    nlinarith
  have h5 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) ⌊y⌋₊]

private lemma prime_le_of_dvd_lcmUpTo {p : ℕ} (hp : p.Prime) {y : ℝ} (hy : 0 ≤ y) (h : p ∣ lcmUpTo y) :
    (p : ℝ) ≤ y := by
  unfold lcmUpTo at h
  have hmem : p ∈ (Nat.lcmUpto ⌊y⌋₊).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, h, Nat.lcmUpto_ne_zero _⟩
  rw [Nat.primeFactors_lcmUpto, Nat.mem_primesLE] at hmem
  exact le_trans (by exact_mod_cast hmem.1) (Nat.floor_le hy)

private lemma lcmUpTo_dvd_of_le {y₁ y : ℝ} (h : y₁ ≤ y) : lcmUpTo y₁ ∣ lcmUpTo y := by
  unfold lcmUpTo Nat.lcmUpto
  exact Finset.lcm_mono (Finset.Icc_subset_Icc_right (Nat.floor_le_floor h))

private lemma k_rpow {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hL : 1 < Real.log x) :
    (k : ℝ) = Real.log x ^ nu k x := by
  have hL0 : 0 < Real.log x := by linarith
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hL0, nu, mul_div_cancel₀ _ hLL.ne', Real.exp_log hk0]

set_option maxHeartbeats 1000000 in
/-- The count at two scales with `log Y₂ = Λ^{μ/B₂}`, from a controller supply at `Y₂` and a passenger supply at
`Y₁ = e^{(Λ − Rλ₂)/m₁}` (Propositions 8.1, 8.2 and the parameter system (8.2)/(8.3) of the source). -/
theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244g_glue_poly (hGRH : ABCarmichael.GRHStatement) (a b μ ν' B₁ B₂ γ e₁ E : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hB₂ : 2 < B₂) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hμa : 1 - a < μ) (hν'1 : μ * (1 - 1 / B₂) < ν') (hν'a : ν' < a) (hν'q : ν' + μ / B₂ < 1)
    (hqb : μ / B₂ < 1 - b) (hB₁ : 1 < B₁) (hB₁a : B₁ * (1 - a) < μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 4)
    (hEe : E < e₁) (he0 : 0 < e₁) (he1 : e₁ ≤ 1)
    (hCtrl : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₂)) ∧
      Y ^ (1 / 2 + 3 * γ) ≤ P.card)
    (hPass : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∃ h : ℕ, 1 ≤ h ∧ (h : ℝ) ≤ Real.sqrt Y ∧ ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt Y < p ∧ (p : ℝ) ≤ Y ∧ (p - 1) ∣ h * lcmUpTo (Real.log Y ^ B₁)) ∧
      Y ^ e₁ ≤ P.card) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b → x ^ E ≤ carmichaelCount k x := by
  obtain ⟨C₁, X₀, hC₁, hcount⟩ := p244g_count hGRH
  obtain ⟨asym1, asym2, -⟩ := p244g_asym
  have hB₂0 : 0 < B₂ := by linarith
  have hB₁0 : 0 < B₁ := by linarith
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = μ / B₂ := ⟨_, rfl⟩
  rw [← hqdef] at hν'q hqb
  have hq0 : 0 < q := by rw [hqdef]; exact div_pos hμ0 hB₂0
  have hqB : q * B₂ = μ := by rw [hqdef]; field_simp
  have hqμ : q < μ := by rw [hqdef]; exact div_lt_self hμ0 (by linarith)
  have h2q : 2 * q < 1 := by
    have : q * 2 < q * B₂ := mul_lt_mul_of_pos_left hB₂ hq0
    linarith
  have hiB : 1 / B₂ < 1 := by rw [div_lt_one hB₂0]; linarith
  have hν'0 : 0 < ν' := lt_of_le_of_lt (mul_nonneg hμ0.le (by linarith)) hν'1
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = B₂ * ν' / μ := ⟨_, rfl⟩
  have hρ1 : B₂ - 1 < ρ := by
    rw [hρdef, lt_div_iff₀ hμ0]
    have h1 := mul_lt_mul_of_pos_left hν'1 hB₂0
    have h2 : B₂ * (μ * (1 - 1 / B₂)) = (B₂ - 1) * μ := by field_simp
    linarith
  have hqρ : q * ρ = ν' := by rw [hqdef, hρdef]; field_simp
  have hμB₁ : 1 - a < μ / B₁ := by rw [lt_div_iff₀ hB₁0]; linarith
  have hμB₁' : μ / B₁ * B₁ = μ := by field_simp
  obtain ⟨ℓ₀, hℓ₀⟩ := p244g_ctrl_polylog C₁ X₀ γ 8 B₂ ρ hC₁ hγ0 hγ1 (by norm_num) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨Λf, hΛf1, hfin⟩ := p244g_final E e₁ b ν' q μ 8 hEe he0.le he1 (by linarith) hb hν'0.le
    hq0.le hν'q h2q hμ1 (by norm_num)
  obtain ⟨Yc, hC⟩ := hCtrl
  obtain ⟨Yp, hP⟩ := hPass
  -- thresholds in `Λ = log x`
  obtain ⟨T1, -, hT1⟩ := asym1 4 ν' a hν'a
  obtain ⟨T2, -, hT2⟩ := asym1 4 (ν' + q) 1 hν'q
  obtain ⟨T3, -, hT3⟩ := asym1 (2 * Real.log (max Yp 1) + 2) 0 (1 - b) (by linarith)
  obtain ⟨T4, -, hT4⟩ := asym1 (max (Real.log (max Yc 1)) ℓ₀) 0 q hq0
  obtain ⟨T5, -, hT5⟩ := asym1 2 (1 - a) (μ / B₁) hμB₁
  obtain ⟨T6, -, hT6⟩ := asym1 8 q (1 - b) hqb
  obtain ⟨T7, -, hT7⟩ := asym2 (8 * μ) (1 - b) (by linarith)
  obtain ⟨T8, -, hT8⟩ := asym2 (4 * b / e₁) (1 - b) (by linarith)
  obtain ⟨T9, -, hT9⟩ := asym1 (4 * Real.log 2 / e₁) 0 (1 - b) (by linarith)
  obtain ⟨T10, -, hT10⟩ := asym1 24 μ 1 hμ1
  obtain ⟨T11, -, hT11⟩ := asym1 21 (2 * q) 1 h2q
  obtain ⟨T12, -, hT12⟩ := asym1 2 (1 - a) μ hμa
  refine ⟨Real.exp (max (max (max (max T1 T2) (max T3 T4)) (max (max T5 T6) (max T7 T8)))
    (max (max (max T9 T10) (max T11 T12)) (max Λf 2))), fun x hx k hk => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hΛ := (Real.le_log_iff_exp_le hx0).2 hx
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, ⟨⟨h9, h10⟩, h11, h12⟩, hΛf, hΛ2⟩ := by
    simpa only [max_le_iff] using hΛ
  obtain ⟨Lam, hLam⟩ : ∃ t : ℝ, t = Real.log x := ⟨_, rfl⟩
  rw [← hLam] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hΛf hΛ2
  have hLam1 : 1 ≤ Lam := by linarith
  have hLam0 : 0 < Lam := by linarith
  have mono : ∀ s t : ℝ, s ≤ t → Lam ^ s ≤ Lam ^ t := fun s t h => Real.rpow_le_rpow_of_exponent_le hLam1 h
  have hpow0 : Lam ^ (0 : ℝ) = 1 := Real.rpow_zero Lam
  -- `k` and `ν`
  have hν := hk
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = nu k x := ⟨_, rfl⟩
  rw [← hνdef] at hν
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [nu] at hνdef; linarith [hν.1]
    · exact h0
  have hkeq : (k : ℝ) = Lam ^ ν := by rw [hνdef, hLam]; exact k_rpow hk1 (by rw [← hLam]; linarith)
  have hka : Lam ^ a ≤ k := by rw [hkeq]; exact mono _ _ hν.1.le
  have hkb : (k : ℝ) ≤ Lam ^ b := by rw [hkeq]; exact mono _ _ hν.2.le
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  -- `R` and `m₁`
  have hLν' : 1 ≤ Lam ^ ν' := Real.one_le_rpow hLam1 hν'0.le
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌈Lam ^ ν'⌉₊ := ⟨_, rfl⟩
  have hR1 : Lam ^ ν' ≤ R := by rw [hRdef]; exact Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ Lam ^ ν' + 1 := by
    rw [hRdef]; exact (Nat.ceil_lt_add_one (by linarith)).le
  have hR1' : (1 : ℝ) ≤ R := le_trans hLν' hR1
  have hR2' : (R : ℝ) ≤ 2 * Lam ^ ν' := by linarith
  have hT1' := hT1 Lam h1
  have hRk : (R : ℝ) ≤ k / 2 := by linarith
  have hRkN : R ≤ k := by
    have : (R : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨m₁, hm₁def⟩ : ∃ m : ℕ, m = k - R := ⟨_, rfl⟩
  have hm₁r : (m₁ : ℝ) = k - R := by rw [hm₁def, Nat.cast_sub hRkN]
  have hm₁k2 : (k : ℝ) / 2 ≤ m₁ := by linarith
  have hm₁1 : 1 ≤ m₁ := by
    have : (0 : ℝ) < m₁ := by linarith
    exact_mod_cast this
  have hm₁1r : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁1
  have hm₁k : (m₁ : ℝ) ≤ k := by linarith
  have hm₁R : m₁ + R = k := by omega
  -- scale 2: `λ₂ = Λ^q`, `Y₂ = e^{λ₂}`
  obtain ⟨lam2, hlam2⟩ : ∃ t : ℝ, t = Lam ^ q := ⟨_, rfl⟩
  have hlam2pos : 0 < lam2 := by rw [hlam2]; exact Real.rpow_pos_of_pos hLam0 q
  have hlam2y : lam2 ^ B₂ = Lam ^ μ := by rw [hlam2, ← Real.rpow_mul hLam0.le, hqB]
  have hlam2ρ : lam2 ^ ρ = Lam ^ ν' := by rw [hlam2, ← Real.rpow_mul hLam0.le, hqρ]
  have hlam2sq : lam2 ^ 2 = Lam ^ (2 * q) := by
    rw [hlam2, ← Real.rpow_natCast (Lam ^ q) 2, ← Real.rpow_mul hLam0.le]
    congr 1; push_cast; ring
  have hRlam : (R : ℝ) * lam2 ≤ Lam / 2 := by
    have h' := hT2 Lam h2
    rw [Real.rpow_one, Real.rpow_add hLam0] at h'
    have : (R : ℝ) * lam2 ≤ 2 * Lam ^ ν' * Lam ^ q := by
      rw [hlam2]; exact mul_le_mul_of_nonneg_right hR2' (Real.rpow_nonneg hLam0.le q)
    linarith
  obtain ⟨Y₂, hY₂⟩ : ∃ t : ℝ, t = Real.exp lam2 := ⟨_, rfl⟩
  have hY₂0 : 0 < Y₂ := by rw [hY₂]; exact Real.exp_pos _
  have hlY₂ : Real.log Y₂ = lam2 := by rw [hY₂, Real.log_exp]
  -- scale 1: `log Y₁ = (Λ − Rλ₂)/m₁`
  have hm₁0 : (0 : ℝ) < m₁ := by linarith
  obtain ⟨L1, hL1⟩ : ∃ t : ℝ, t = (Lam - R * lam2) / m₁ := ⟨_, rfl⟩
  have hL1m : (m₁ : ℝ) * L1 = Lam - R * lam2 := by rw [hL1]; field_simp
  have hLb : Lam / Lam ^ b = Lam ^ (1 - b) := by
    rw [Real.rpow_sub hLam0, Real.rpow_one]
  have hLa : Lam / Lam ^ a = Lam ^ (1 - a) := by
    rw [Real.rpow_sub hLam0, Real.rpow_one]
  have hLbpos : 0 < Lam ^ b := Real.rpow_pos_of_pos hLam0 b
  have hLapos : 0 < Lam ^ a := Real.rpow_pos_of_pos hLam0 a
  have hL1lo : Lam ^ (1 - b) / 2 ≤ L1 := by
    rw [← hLb, hL1, div_div, le_div_iff₀ hm₁0]
    have hb2 : 0 < Lam ^ b * 2 := mul_pos hLbpos two_pos
    have h' : Lam / (Lam ^ b * 2) * m₁ ≤ Lam / (Lam ^ b * 2) * k :=
      mul_le_mul_of_nonneg_left hm₁k (div_nonneg hLam0.le hb2.le)
    have h'' : Lam / (Lam ^ b * 2) * k ≤ Lam / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hb2 (by norm_num)]
      have := mul_le_mul_of_nonneg_left hkb hLam0.le
      linarith
    linarith
  have hL1hi : L1 ≤ 2 * Lam ^ (1 - a) := by
    rw [← hLa, hL1, div_le_iff₀ hm₁0]
    have hR0 : (0 : ℝ) ≤ R * lam2 := mul_nonneg (Nat.cast_nonneg _) hlam2pos.le
    have h' : 2 * (Lam / Lam ^ a) * (k / 2) ≤ 2 * (Lam / Lam ^ a) * m₁ :=
      mul_le_mul_of_nonneg_left hm₁k2 (mul_nonneg (by norm_num) (div_nonneg hLam0.le hLapos.le))
    have h'' : 2 * (Lam / Lam ^ a) * (k / 2) = Lam / Lam ^ a * k := by ring
    have h''' : Lam ≤ Lam / Lam ^ a * k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLapos]; exact mul_le_mul_of_nonneg_left hka hLam0.le
    linarith
  have hL1pos : 0 < L1 := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hLam0 _) two_pos) hL1lo
  obtain ⟨Y₁, hY₁⟩ : ∃ t : ℝ, t = Real.exp L1 := ⟨_, rfl⟩
  have hY₁0 : 0 < Y₁ := by rw [hY₁]; exact Real.exp_pos _
  have hlY₁ : Real.log Y₁ = L1 := by rw [hY₁, Real.log_exp]
  have hsqY₁ : Real.sqrt Y₁ = Real.exp (L1 / 2) := by
    rw [Real.sqrt_eq_rpow, hY₁, ← Real.exp_mul]; ring_nf
  -- the threshold facts at this `Λ`
  have hT3' := hT3 Lam h3
  have hT4' := hT4 Lam h4
  rw [hpow0, mul_one] at hT3' hT4'
  have hYp : Yp ≤ Y₁ := by
    have : Real.log (max Yp 1) ≤ L1 := by linarith
    calc Yp ≤ max Yp 1 := le_max_left _ _
      _ = Real.exp (Real.log (max Yp 1)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Y₁ := by rw [hY₁]; exact Real.exp_le_exp.2 this
  have hYc : Yc ≤ Y₂ := by
    have : Real.log (max Yc 1) ≤ lam2 := by rw [hlam2]; linarith [le_max_left (Real.log (max Yc 1)) ℓ₀]
    calc Yc ≤ max Yc 1 := le_max_left _ _
      _ = Real.exp (Real.log (max Yc 1)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Y₂ := by rw [hY₂]; exact Real.exp_le_exp.2 this
  have hℓ₀Y₂ : ℓ₀ ≤ Real.log Y₂ := by rw [hlY₂, hlam2]; linarith [le_max_right (Real.log (max Yc 1)) ℓ₀]
  have hT5' := hT5 Lam h5
  have hL1μ : L1 ≤ Lam ^ (μ / B₁) := by linarith
  have hy₁ : L1 ^ B₁ ≤ Lam ^ μ := by
    have := Real.rpow_le_rpow hL1pos.le hL1μ hB₁0.le
    rwa [← Real.rpow_mul hLam0.le, hμB₁'] at this
  have hT6' := hT6 Lam h6
  have hlam2L1 : lam2 ≤ L1 / 4 := by rw [hlam2]; linarith
  have hT7' := hT7 Lam h7
  have hLμ0 : 0 < Lam ^ μ := Real.rpow_pos_of_pos hLam0 μ
  have hylog : Real.log (Lam ^ μ) = μ * Real.log Lam := Real.log_rpow hLam0 μ
  have hySq : Lam ^ μ < Real.sqrt Y₁ := by
    rw [hsqY₁, ← Real.exp_log hLμ0, hylog]
    exact Real.exp_lt_exp.2 (by linarith)
  have hY₂sq : Y₂ < Real.sqrt Y₁ := by
    rw [hsqY₁, hY₂]
    exact Real.exp_lt_exp.2 (by linarith)
  -- the two supplies
  obtain ⟨h₂, hh₂1, hh₂Y, P, hPp, hPN⟩ := hC Y₂ hYc
  obtain ⟨h₁, hh₁1, hh₁Y, P₁, hP₁p, hP₁N⟩ := hP Y₁ hYp
  rw [hlY₂, hlam2y] at hPp
  rw [hlY₁] at hP₁p
  -- the modulus `M = h₁ h₂ L_y`, `y = Λ^μ`
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = h₁ * h₂ * lcmUpTo (Lam ^ μ) := ⟨_, rfl⟩
  have hLy1 : 1 ≤ lcmUpTo (Lam ^ μ) := Nat.lcmUpto_pos _
  have hM1 : 1 ≤ M := by rw [hMdef]; exact Nat.mul_pos (Nat.mul_pos hh₁1 hh₂1) hLy1
  have hPM : ∀ p ∈ P, (p - 1) ∣ M := fun p hp => by
    rw [hMdef, mul_assoc]; exact Dvd.dvd.mul_left (hPp p hp).2.2.2 h₁
  have hlogM : Real.log M ≤ 8 * Lam ^ μ := by
    have hh₁r : (1 : ℝ) ≤ h₁ := by exact_mod_cast hh₁1
    have hh₂r : (1 : ℝ) ≤ h₂ := by exact_mod_cast hh₂1
    have hLyr : (1 : ℝ) ≤ lcmUpTo (Lam ^ μ) := by exact_mod_cast hLy1
    have hh₁0 : (0 : ℝ) < h₁ := by linarith
    have hh₂0 : (0 : ℝ) < h₂ := by linarith
    have hLy0 : (0 : ℝ) < lcmUpTo (Lam ^ μ) := by linarith
    rw [hMdef]; push_cast
    rw [Real.log_mul (mul_pos hh₁0 hh₂0).ne' hLy0.ne', Real.log_mul hh₁0.ne' hh₂0.ne']
    have e1 : Real.log h₁ ≤ L1 := by
      have := Real.log_le_log hh₁0 hh₁Y
      rw [hsqY₁, Real.log_exp] at this; linarith
    have e2 : Real.log h₂ ≤ lam2 := by
      have := Real.log_le_log hh₂0 hh₂Y
      rwa [hlY₂] at this
    have e3 := log_lcmUpTo_le (Lam ^ μ) hLμ0.le
    have e4 := hT12 Lam h12
    have e5 : lam2 ≤ Lam ^ μ := by rw [hlam2]; exact mono _ _ hqμ.le
    linarith
  have hctrl := hℓ₀ Y₂ hY₂0 hℓ₀Y₂ P M R (fun p hp => ⟨(hPp p hp).1, (hPp p hp).2.1, (hPp p hp).2.2.1⟩)
    hPN hM1 hPM (by rw [hlY₂, hlam2y]; exact hlogM) (by rw [hlY₂, hlam2ρ]; exact hR1)
    (by rw [hlY₂, hlam2ρ]; exact hR2)
  obtain ⟨hCH, hκ, hD⟩ := hctrl
  rw [hlY₂] at hκ hD
  rw [hlam2y] at hD
  -- the passengers
  have hpass : ∀ p ∈ P₁, p.Prime ∧ Y₂ < p ∧ (p - 1) ∣ M ∧ ¬ p ∣ M := by
    intro p hp
    obtain ⟨hpp, hpsq, -, hpdvd⟩ := hP₁p p hp
    refine ⟨hpp, lt_trans hY₂sq hpsq, ?_, ?_⟩
    · rw [hMdef]
      exact hpdvd.trans ((mul_dvd_mul_left h₁ (lcmUpTo_dvd_of_le hy₁)).trans
        (by rw [mul_right_comm]; exact dvd_mul_right _ _))
    · intro hdvd
      rw [hMdef] at hdvd
      rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h' | h'
      · rcases (Nat.Prime.dvd_mul hpp).1 h' with h'' | h''
        · have := Nat.le_of_dvd (by omega) h''
          have : (p : ℝ) ≤ h₁ := by exact_mod_cast this
          linarith
        · have := Nat.le_of_dvd (by omega) h''
          have : (p : ℝ) ≤ h₂ := by exact_mod_cast this
          linarith
      · have := prime_le_of_dvd_lcmUpTo hpp hLμ0.le h'
        linarith
  -- `2m₁ ≤ n₁`
  have hn₁ : Real.exp (e₁ * L1) ≤ P₁.card := by
    calc Real.exp (e₁ * L1) = Y₁ ^ e₁ := by rw [Real.rpow_def_of_pos hY₁0, hlY₁, mul_comm]
      _ ≤ P₁.card := hP₁N
  have h2m : 2 * m₁ ≤ P₁.card := by
    have hT8' := hT8 Lam h8
    have hT9' := hT9 Lam h9
    rw [hpow0, mul_one] at hT9'
    have he0' : e₁ ≠ 0 := he0.ne'
    have he4 : (0 : ℝ) ≤ e₁ / 4 := div_nonneg he0.le (by norm_num)
    have hlogk : Real.log 2 + b * Real.log Lam ≤ e₁ * L1 := by
      have a3 : b * Real.log Lam ≤ e₁ / 4 * Lam ^ (1 - b) := by
        have h' := mul_le_mul_of_nonneg_left hT8' he4
        have e : e₁ / 4 * (4 * b / e₁ * Real.log Lam) = b * Real.log Lam := by field_simp
        linarith
      have a4 : Real.log 2 ≤ e₁ / 4 * Lam ^ (1 - b) := by
        have h' := mul_le_mul_of_nonneg_left hT9' he4
        have e : e₁ / 4 * (4 * Real.log 2 / e₁) = Real.log 2 := by field_simp
        linarith
      have a5 := mul_le_mul_of_nonneg_left hL1lo he0.le
      linarith
    have hk2 : 2 * (k : ℝ) ≤ Real.exp (e₁ * L1) := by
      calc 2 * (k : ℝ) ≤ 2 * Lam ^ b := by linarith
        _ = Real.exp (Real.log 2 + b * Real.log Lam) := by
            rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hLam0,
              mul_comm b]
        _ ≤ Real.exp (e₁ * L1) := Real.exp_le_exp.2 hlogk
    have : (2 * m₁ : ℝ) ≤ P₁.card := by linarith
    exact_mod_cast this
  -- the size, `λ(n) ≤ x`, and the count
  have hsize : Y₁ ^ m₁ * Y₂ ^ R ≤ x := by
    rw [hY₁, hY₂, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hL1m]
    rw [show Lam - R * lam2 + R * lam2 = Lam by ring, hLam, Real.exp_log hx0]
  have hWx : 8 * Lam ^ μ + 7 * lam2 ^ 2 ≤ 1 * Real.log x := by
    have t10 := hT10 Lam h10
    have t11 := hT11 Lam h11
    rw [Real.rpow_one] at t10 t11
    rw [hlam2sq, ← hLam]; linarith
  have hcnt := hcount Y₂ (Y₂ ^ (-γ)) P M R hCH P₁ m₁ hpass hm₁1 h2m x 1 Y₁ (7 * lam2)
    (8 * Lam ^ μ + 7 * lam2 ^ 2) (fun p hp => (hP₁p p hp).2.2.1) hsize hκ hD hWx
  rw [hm₁R] at hcnt
  have hF := hfin Lam hΛf k R lam2 (8 * Lam ^ μ) hk1r hkb hR1' hR2 hlam2pos.le
    (by rw [hlam2]; have := Real.rpow_nonneg hLam0.le q; linarith) le_rfl
  -- `m₁ log(n₁/(2m₁)) ≥ e₁(Λ − Rλ₂) − k log 2k`
  have hn₁0 : (0 : ℝ) < P₁.card := lt_of_lt_of_le (Real.exp_pos _) hn₁
  have hlogn₁ : e₁ * L1 ≤ Real.log P₁.card := by
    have := Real.log_le_log (Real.exp_pos _) hn₁; rwa [Real.log_exp] at this
  have hmlog : e₁ * (Lam - R * lam2) - k * Real.log (2 * k) ≤ m₁ * Real.log (P₁.card / (2 * m₁)) := by
    rw [Real.log_div hn₁0.ne' (mul_pos two_pos hm₁0).ne', mul_sub]
    have a1 : (m₁ : ℝ) * (e₁ * L1) ≤ m₁ * Real.log P₁.card := mul_le_mul_of_nonneg_left hlogn₁ hm₁0.le
    have a2 : (m₁ : ℝ) * Real.log (2 * m₁) ≤ k * Real.log (2 * k) :=
      mul_le_mul hm₁k (Real.log_le_log (mul_pos two_pos hm₁0) (by linarith)) (Real.log_nonneg (by linarith))
        (by linarith)
    have a3 : (m₁ : ℝ) * (e₁ * L1) = e₁ * (Lam - R * lam2) := by rw [← hL1m]; ring
    linarith
  have hexp : Real.exp (E * Lam) ≤ carmichaelCountFlat k x 1 := by
    refine le_trans (Real.exp_le_exp.2 ?_) hcnt
    linarith
  calc x ^ E = Real.exp (E * Lam) := by rw [Real.rpow_def_of_pos hx0, hLam, mul_comm]
    _ ≤ carmichaelCountFlat k x 1 := hexp
    _ ≤ carmichaelCount k x := flat_le k x 1
