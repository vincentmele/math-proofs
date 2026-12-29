import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2
import Theorems.Thm_GP2aLowerHalf_p244g_asym
import Theorems.Thm_GP2aLowerHalf_p244g_count
import Theorems.Thm_GP2aLowerHalf_p244g_ctrl_power
import Theorems.Thm_GP2aLowerHalf_p244g_lichtman
import Theorems.Thm_GP2aLowerHalf_p244g_grhpass
import Theorems.Thm_GP2aLowerHalf_p244g_final

open GP2aLowerHalf

private lemma log_lcmUpTo_le (y : ℝ) (hy : 0 ≤ y) : Real.log (lcmUpTo y : ℝ) ≤ 6 * y := by
  unfold lcmUpTo
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h1 := Chebyshev.psi_le_const_mul_self (x := (⌊y⌋₊ : ℝ)) (Nat.cast_nonneg _)
  have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h3 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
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

private lemma k_rpow {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hL : 1 < Real.log x) :
    (k : ℝ) = Real.log x ^ nu k x := by
  have hL0 : 0 < Real.log x := by linarith
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos hL0, nu, mul_div_cancel₀ _ hLL.ne', Real.exp_log hk0]

/-- `⌊log₂ n⌋ ≤ 2 log n` for `n ≥ 1`. -/
private lemma natlog_le (n : ℕ) (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

set_option maxHeartbeats 2000000 in
/-- The count at two scales of Theorem 1.3: Lichtman's controllers at `Y₂ = Λ^{c₂}`, `c₂ = 5ν'/2`, and passengers
under GRH at `Y₁` (parameter system (8.1) of the source). -/
theorem solution (hGRH : ABCarmichael.GRHStatement) (a b μ s ν' θ ε' β E : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hμ0 : 0 < μ) (hμa : 1 - a < μ) (hμs : μ < s)
    (hsν : s < ν') (hν'a : ν' < a) (hνs : 3 / 4 * ν' < s) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2)
    (hε0 : 0 < ε') (hε1 : ε' < 1) (he0 : 0 < θ * (1 - (1 - a) / μ - 3 * ε'))
    (hE : E < θ * (1 - (1 - a) / μ - 3 * ε')) (hβ : 0 < β) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ, nu k x ∈ Set.Ioo a b → x ^ E ≤ carmichaelCountFlat k x β := by
  obtain ⟨C₁, X₀, hC₁, hcount⟩ := p244g_count hGRH
  obtain ⟨asym1, asym2, -⟩ := p244g_asym
  have hν'0 : 0 < ν' := by linarith
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = 5 / 2 * ν' := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = s / c₂ := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact div_nonneg hs0.le hc₂0.le
  have hσ1 : σ < 2 / 5 := by rw [hσ, div_lt_iff₀ hc₂0, hc₂]; linarith
  have hσc : c₂ * σ = s := by rw [hσ]; field_simp
  obtain ⟨Yp0, hpow⟩ := p244g_ctrl_power C₁ X₀ σ hC₁ hσ0 hσ1
  obtain ⟨YL, hlich⟩ := p244g_lichtman
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  obtain ⟨YG, hgp⟩ := p244g_grhpass hGRH θ (μ / (1 - a)) (2 * μ / (1 - b)) ε' hθ0 hθ1
    (by rw [lt_div_iff₀ h1a]; linarith)
    (by rw [div_le_div_iff₀ h1a h1b]; nlinarith) hε0 hε1
  obtain ⟨e₁, he₁⟩ : ∃ e : ℝ, e = θ * (1 - (1 - a) / μ - 3 * ε') := ⟨_, rfl⟩
  rw [← he₁] at he0 hE
  have he₁1 : e₁ ≤ 1 := by
    rw [he₁]
    have : (1 - a) / μ ≥ 0 := div_nonneg h1a.le hμ0.le
    have h' := mul_le_mul_of_nonneg_left (show 1 - (1 - a) / μ - 3 * ε' ≤ 1 by linarith) hθ0.le
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 - ν') / 4 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; linarith
  obtain ⟨Λf, hΛf1, hfin⟩ := p244g_final E e₁ b ν' q s 8 hE he0.le he₁1 (by linarith) hb hν'0.le
    hq0.le (by rw [hq]; linarith) (by rw [hq]; linarith) (by linarith) (by norm_num)
  have hθε : 0 < θ * (1 - ε') := mul_pos hθ0 (by linarith)
  -- thresholds in `Λ`
  obtain ⟨T1, -, hT1⟩ := asym1 4 ν' a hν'a
  obtain ⟨T2, -, hT2⟩ := asym1 4 (ν' + q) 1 (by rw [hq]; linarith)
  obtain ⟨T3, -, hT3⟩ := asym2 c₂ q hq0
  obtain ⟨T4, -, hT4⟩ := asym2 (8 * (c₂ + μ)) (1 - b) h1b
  obtain ⟨T5, -, hT5⟩ := asym1 (8 + 8 / (θ * (1 - ε')) + 4 * Real.log (max YG 1)) 0 (1 - b) h1b
  obtain ⟨T8, -, hT8⟩ := asym2 (4 * b / e₁) (1 - b) h1b
  obtain ⟨T9, -, hT9⟩ := asym1 (4 * Real.log 2 / e₁) 0 (1 - b) h1b
  obtain ⟨T10, -, hT10⟩ := asym1 6 (1 - a) s (by linarith)
  obtain ⟨T11, -, hT11⟩ := asym1 18 μ s hμs
  obtain ⟨T12, -, hT12⟩ := asym2 (36 * c₂) (s - 3 / 4 * ν') (by linarith)
  obtain ⟨T13, -, hT13⟩ := asym1 (2 / β) s 1 (by linarith)
  obtain ⟨T14, -, hT14⟩ := asym1 (14 / β) (1 / 2) 1 (by norm_num)
  refine ⟨Real.exp (max (max (max (max T1 T2) (max T3 T4)) (max (max T5 T8) (max T9 T10)))
    (max (max (max T11 T12) (max T13 T14)) (max (max Λf 3)
      (max (Real.exp (Real.log (max (max YL Yp0) 1) / c₂)) (Real.exp (2 * Real.log (2 / θ) / (1 - b))))))),
    fun x hx k hk => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hΛ := (Real.le_log_iff_exp_le hx0).2 hx
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h8⟩, h9, h10⟩, ⟨⟨h11, h12⟩, h13, h14⟩, ⟨hΛf, hΛ3⟩, hΛY, hΛθ⟩ := by
    simpa only [max_le_iff] using hΛ
  obtain ⟨Lam, hLam⟩ : ∃ t : ℝ, t = Real.log x := ⟨_, rfl⟩
  rw [← hLam] at h1 h2 h3 h4 h5 h8 h9 h10 h11 h12 h13 h14 hΛf hΛ3 hΛY hΛθ
  have hLam1 : 1 ≤ Lam := by linarith
  have hLam0 : 0 < Lam := by linarith
  have hlL : 0 < Real.log Lam := Real.log_pos (by linarith)
  have mono : ∀ p r : ℝ, p ≤ r → Lam ^ p ≤ Lam ^ r := fun p r h => Real.rpow_le_rpow_of_exponent_le hLam1 h
  have hpow0 : Lam ^ (0 : ℝ) = 1 := Real.rpow_zero Lam
  -- `k`, `R`, `m₁`
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = nu k x := ⟨_, rfl⟩
  have hν := hk
  rw [← hνdef] at hν
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp [nu] at hνdef; linarith [hν.1]
    · exact h0
  have hkeq : (k : ℝ) = Lam ^ ν := by rw [hνdef, hLam]; exact k_rpow hk1 (by rw [← hLam]; linarith)
  have hka : Lam ^ a ≤ k := by rw [hkeq]; exact mono _ _ hν.1.le
  have hkb : (k : ℝ) ≤ Lam ^ b := by rw [hkeq]; exact mono _ _ hν.2.le
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hLν' : 1 ≤ Lam ^ ν' := Real.one_le_rpow hLam1 hν'0.le
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌈Lam ^ ν'⌉₊ := ⟨_, rfl⟩
  have hR1 : Lam ^ ν' ≤ R := by rw [hRdef]; exact Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ Lam ^ ν' + 1 := by rw [hRdef]; exact (Nat.ceil_lt_add_one (by linarith)).le
  have hR1' : (1 : ℝ) ≤ R := le_trans hLν' hR1
  have hR2' : (R : ℝ) ≤ 2 * Lam ^ ν' := by linarith
  have hT1' := hT1 Lam h1
  have hRk : (R : ℝ) ≤ k / 2 := by linarith
  have hRkN : R ≤ k := by
    have : (R : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨m₁, hm₁def⟩ : ∃ m : ℕ, m = k - R := ⟨_, rfl⟩
  have hm₁r : (m₁ : ℝ) = k - R := by rw [hm₁def, Nat.cast_sub hRkN]
  have hm₁0 : (0 : ℝ) < m₁ := by linarith
  have hm₁1 : 1 ≤ m₁ := by exact_mod_cast hm₁0
  have hm₁k : (m₁ : ℝ) ≤ k := by linarith
  have hm₁R : m₁ + R = k := by omega
  -- scale 2: `λ₂ = c₂ log Λ`, `Y₂ = e^{λ₂} = Λ^{c₂}`
  obtain ⟨lam2, hlam2⟩ : ∃ t : ℝ, t = c₂ * Real.log Lam := ⟨_, rfl⟩
  have hlam2pos : 0 < lam2 := by rw [hlam2]; exact mul_pos hc₂0 hlL
  have hT3' := hT3 Lam h3
  have hlam2q : lam2 ≤ Lam ^ q := by rw [hlam2]; exact hT3'
  obtain ⟨Y₂, hY₂⟩ : ∃ t : ℝ, t = Real.exp lam2 := ⟨_, rfl⟩
  have hY₂0 : 0 < Y₂ := by rw [hY₂]; exact Real.exp_pos _
  have hlY₂ : Real.log Y₂ = lam2 := by rw [hY₂, Real.log_exp]
  have hY₂L : ∀ r : ℝ, Y₂ ^ r = Lam ^ (c₂ * r) := fun r => by
    rw [Real.rpow_def_of_pos hY₂0, hlY₂, Real.rpow_def_of_pos hLam0, hlam2]; ring_nf
  have hY₂25 : Y₂ ^ (2 / 5 : ℝ) = Lam ^ ν' := by rw [hY₂L, hc₂]; ring_nf
  have hY₂1 : 1 ≤ Y₂ := by rw [hY₂]; exact Real.one_le_exp hlam2pos.le
  have hRlam : (R : ℝ) * lam2 ≤ Lam / 2 := by
    have h' := hT2 Lam h2
    rw [Real.rpow_one, Real.rpow_add hLam0] at h'
    have : (R : ℝ) * lam2 ≤ 2 * Lam ^ ν' * Lam ^ q :=
      mul_le_mul hR2' hlam2q hlam2pos.le (by linarith)
    linarith
  have hYbig : max (max YL Yp0) 1 ≤ Y₂ := by
    have h' : Real.log (max (max YL Yp0) 1) / c₂ ≤ Real.log Lam := by
      rw [Real.le_log_iff_exp_le hLam0]; exact hΛY
    rw [div_le_iff₀ hc₂0] at h'
    calc max (max YL Yp0) 1 = Real.exp (Real.log (max (max YL Yp0) 1)) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Y₂ := by rw [hY₂, hlam2]; exact Real.exp_le_exp.2 (by linarith)
  have hYL : YL ≤ Y₂ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hYbig
  have hYp0 : Yp0 ≤ Y₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hYbig
  -- scale 1
  obtain ⟨L1, hL1⟩ : ∃ t : ℝ, t = (Lam - R * lam2) / m₁ := ⟨_, rfl⟩
  have hL1m : (m₁ : ℝ) * L1 = Lam - R * lam2 := by rw [hL1]; field_simp
  have hLbpos : 0 < Lam ^ b := Real.rpow_pos_of_pos hLam0 b
  have hLapos : 0 < Lam ^ a := Real.rpow_pos_of_pos hLam0 a
  have hL1lo : Lam ^ (1 - b) / 2 ≤ L1 := by
    rw [show Lam ^ (1 - b) = Lam / Lam ^ b by rw [Real.rpow_sub hLam0, Real.rpow_one], hL1, div_div,
      le_div_iff₀ hm₁0]
    have hb2 : 0 < Lam ^ b * 2 := mul_pos hLbpos two_pos
    have h' : Lam / (Lam ^ b * 2) * m₁ ≤ Lam / (Lam ^ b * 2) * k :=
      mul_le_mul_of_nonneg_left hm₁k (div_nonneg hLam0.le hb2.le)
    have h'' : Lam / (Lam ^ b * 2) * k ≤ Lam / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hb2 (by norm_num)]
      have := mul_le_mul_of_nonneg_left hkb hLam0.le
      linarith
    linarith
  have hL1hi : L1 ≤ 2 * Lam ^ (1 - a) := by
    rw [show Lam ^ (1 - a) = Lam / Lam ^ a by rw [Real.rpow_sub hLam0, Real.rpow_one], hL1,
      div_le_iff₀ hm₁0]
    have hR0 : (0 : ℝ) ≤ R * lam2 := mul_nonneg (Nat.cast_nonneg _) hlam2pos.le
    have h' : 2 * (Lam / Lam ^ a) * (k / 2) ≤ 2 * (Lam / Lam ^ a) * m₁ :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (div_nonneg hLam0.le hLapos.le))
    have h''' : Lam ≤ Lam / Lam ^ a * k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLapos]; exact mul_le_mul_of_nonneg_left hka hLam0.le
    linarith
  have hT4' := hT4 Lam h4
  have hT5' := hT5 Lam h5
  rw [hpow0, mul_one] at hT5'
  have hL1big : 2 * (c₂ + μ) * Real.log Lam + 2 + 1 / (θ * (1 - ε')) + Real.log (max YG 1) ≤ L1 := by
    have : 4 / (θ * (1 - ε')) = 4 * (1 / (θ * (1 - ε'))) := by ring
    have : 8 / (θ * (1 - ε')) = 8 * (1 / (θ * (1 - ε'))) := by ring
    have : 0 ≤ 1 / (θ * (1 - ε')) := (one_div_pos.2 hθε).le
    linarith
  have hL1pos : 0 < L1 := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hLam0 _) two_pos) hL1lo
  obtain ⟨Y₁, hY₁⟩ : ∃ t : ℝ, t = Real.exp L1 := ⟨_, rfl⟩
  have hY₁0 : 0 < Y₁ := by rw [hY₁]; exact Real.exp_pos _
  have hlY₁ : Real.log Y₁ = L1 := by rw [hY₁, Real.log_exp]
  have hYG : YG ≤ Y₁ := by
    have hl0 : 0 ≤ Real.log (max YG 1) := Real.log_nonneg (le_max_right _ _)
    calc YG ≤ max YG 1 := le_max_left _ _
      _ = Real.exp (Real.log (max YG 1)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))).symm
      _ ≤ Y₁ := by
          rw [hY₁]; refine Real.exp_le_exp.2 ?_
          have : 0 ≤ 2 * (c₂ + μ) * Real.log Lam := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hlL.le
          have : 0 ≤ 1 / (θ * (1 - ε')) := (one_div_pos.2 hθε).le
          linarith
  -- `0.55 Y₁` exceeds `Y₂`, `y = Λ^μ`, `z = Y₂^{3/10}` and the multiplier
  have h055 : Real.log 0.55 > -1 := by
    rw [gt_iff_lt, Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_neg_one_lt_d9
    linarith
  have h55Y₁ : Real.exp (L1 - 1) ≤ 0.55 * Y₁ := by
    rw [hY₁, show (0.55 : ℝ) * Real.exp L1 = Real.exp (Real.log 0.55 + L1) by
      rw [Real.exp_add, Real.exp_log (by norm_num)]]
    exact Real.exp_le_exp.2 (by linarith)
  have hLlog : Real.log Lam ≤ Lam ^ (1 - b) / 8 / (c₂ + μ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hY₂55 : Y₂ ≤ 0.55 * Y₁ := by
    refine le_trans ?_ h55Y₁
    rw [hY₂]; refine Real.exp_le_exp.2 ?_
    rw [hlam2]
    have := mul_pos hμ0 hlL
    have := mul_pos hc₂0 hlL
    have : 0 ≤ 1 / (θ * (1 - ε')) := (one_div_pos.2 hθε).le
    have : 0 ≤ Real.log (max YG 1) := Real.log_nonneg (le_max_right _ _)
    linarith
  have hy55 : Lam ^ μ < 0.55 * Y₁ := by
    refine lt_of_lt_of_le ?_ h55Y₁
    rw [← Real.exp_log (Real.rpow_pos_of_pos hLam0 μ), Real.log_rpow hLam0]
    refine Real.exp_lt_exp.2 ?_
    have := mul_pos hμ0 hlL
    have := mul_pos hc₂0 hlL
    have : 0 ≤ 1 / (θ * (1 - ε')) := (one_div_pos.2 hθε).le
    have : 0 ≤ Real.log (max YG 1) := Real.log_nonneg (le_max_right _ _)
    linarith
  -- the controllers (Lichtman) and the passengers (GRH)
  obtain ⟨P, hPp, hPN⟩ := hlich Y₂ hYL
  set z : ℝ := Y₂ ^ (3 / 10 : ℝ) with hz
  have hz0 : 0 ≤ z := Real.rpow_nonneg hY₂0.le _
  have hzY₂ : z ≤ Y₂ := by
    rw [hz]
    calc Y₂ ^ (3 / 10 : ℝ) ≤ Y₂ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY₂1 (by norm_num)
      _ = Y₂ := Real.rpow_one Y₂
  -- the ratio `log y / log log Y₁^θ` lies in `[μ/(1−a), 2μ/(1−b)]`
  have hlogT : Real.log (Y₁ ^ θ) = θ * L1 := by rw [Real.log_rpow hY₁0, hlY₁]
  have hθL1 : 1 < θ * L1 := by
    have h' : 1 / (θ * (1 - ε')) + 1 ≤ L1 := by
      have := mul_pos hμ0 hlL
      have := mul_pos hc₂0 hlL
      have : 0 ≤ Real.log (max YG 1) := Real.log_nonneg (le_max_right _ _)
      linarith
    have h'' : θ * (1 / (θ * (1 - ε'))) ≥ 1 := by
      rw [ge_iff_le, mul_one_div, le_div_iff₀ hθε]
      have := mul_pos hθ0 hε0
      linarith
    have h3 := mul_le_mul_of_nonneg_left h' hθ0.le
    linarith
  have hLL : 0 < Real.log (θ * L1) := Real.log_pos hθL1
  have hlogy : Real.log (Lam ^ μ) = μ * Real.log Lam := Real.log_rpow hLam0 μ
  have hb₁ : μ / (1 - a) ≤ Real.log (Lam ^ μ) / Real.log (Real.log (Y₁ ^ θ)) := by
    rw [hlogT, hlogy, div_le_div_iff₀ h1a hLL]
    have hup : Real.log (θ * L1) ≤ (1 - a) * Real.log Lam := by
      have h' : θ * L1 ≤ Lam ^ (1 - a) := by
        have h1' := mul_le_mul_of_nonneg_left hL1hi hθ0.le
        have h2' := Real.rpow_pos_of_pos hLam0 (1 - a)
        have h3' := mul_le_mul_of_nonneg_right (show 2 * θ ≤ 1 by linarith) h2'.le
        linarith
      have := Real.log_le_log (by linarith) h'
      rwa [Real.log_rpow hLam0] at this
    have := mul_le_mul_of_nonneg_left hup hμ0.le
    linarith
  have hb₂ : Real.log (Lam ^ μ) / Real.log (Real.log (Y₁ ^ θ)) ≤ 2 * μ / (1 - b) := by
    rw [hlogT, hlogy, div_le_div_iff₀ hLL h1b]
    have hlow : (1 - b) * Real.log Lam / 2 ≤ Real.log (θ * L1) := by
      have h' : θ * (Lam ^ (1 - b) / 2) ≤ θ * L1 := mul_le_mul_of_nonneg_left hL1lo hθ0.le
      have h'' : Real.log (θ * (Lam ^ (1 - b) / 2)) = Real.log (θ / 2) + (1 - b) * Real.log Lam := by
        rw [show θ * (Lam ^ (1 - b) / 2) = θ / 2 * Lam ^ (1 - b) by ring,
          Real.log_mul (div_pos hθ0 two_pos).ne' (Real.rpow_pos_of_pos hLam0 _).ne', Real.log_rpow hLam0]
      have h3 := Real.log_le_log (mul_pos hθ0 (div_pos (Real.rpow_pos_of_pos hLam0 _) two_pos)) h'
      have h4 : 2 * Real.log (2 / θ) / (1 - b) ≤ Real.log Lam := by
        rw [Real.le_log_iff_exp_le hLam0]; exact hΛθ
      rw [div_le_iff₀ h1b] at h4
      have h5 : Real.log (θ / 2) = -Real.log (2 / θ) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have := mul_le_mul_of_nonneg_left hlow hμ0.le
    linarith
  have hy1 : 1 ≤ Lam ^ μ := Real.one_le_rpow hLam1 hμ0.le
  obtain ⟨h, hh1, hhY, P₁, hP₁p, hP₁N⟩ := hgp Y₁ hYG (Lam ^ μ) hy1 hb₁ hb₂
  -- the modulus `M = h L_y L_z^{⌊log₂ Y₂⌋}`
  obtain ⟨E₂, hE₂⟩ : ∃ n : ℕ, n = Nat.log 2 ⌊Y₂⌋₊ := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = h * lcmUpTo (Lam ^ μ) * lcmUpTo z ^ E₂ := ⟨_, rfl⟩
  have hLy1 : 1 ≤ lcmUpTo (Lam ^ μ) := Nat.lcmUpto_pos _
  have hLz1 : 1 ≤ lcmUpTo z := Nat.lcmUpto_pos _
  have hM1 : 1 ≤ M := by
    rw [hMdef]; exact Nat.mul_pos (Nat.mul_pos hh1 hLy1) (pow_pos hLz1 _)
  rw [← hE₂] at hPp
  have hPM : ∀ p ∈ P, (p - 1) ∣ M := fun p hp => by
    rw [hMdef]; exact Dvd.dvd.mul_left (hPp p hp).2.2.2 _
  have hlogM : Real.log M ≤ Y₂ ^ σ := by
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
    have hLy0 : (0 : ℝ) < lcmUpTo (Lam ^ μ) := by exact_mod_cast hLy1
    have hLz0 : (0 : ℝ) < lcmUpTo z := by exact_mod_cast hLz1
    rw [hMdef]; push_cast
    rw [Real.log_mul (mul_pos hh0 hLy0).ne' (pow_pos hLz0 _).ne', Real.log_mul hh0.ne' hLy0.ne',
      Real.log_pow]
    have e1 : Real.log h ≤ L1 := by
      have := Real.log_le_log hh0 hhY
      rw [Real.log_rpow hY₁0, hlY₁] at this
      have : 0 ≤ θ * (1 - ε') * L1 := mul_nonneg hθε.le hL1pos.le
      linarith
    have e2 := log_lcmUpTo_le (Lam ^ μ) (by linarith)
    have e3 := log_lcmUpTo_le z hz0
    have e4 : (E₂ : ℝ) ≤ 2 * lam2 := by
      rw [hE₂]
      have hfl : 1 ≤ ⌊Y₂⌋₊ := Nat.le_floor (by exact_mod_cast hY₂1)
      refine le_trans (natlog_le _ hfl) ?_
      have : Real.log (⌊Y₂⌋₊ : ℝ) ≤ Real.log Y₂ :=
        Real.log_le_log (by exact_mod_cast hfl) (Nat.floor_le hY₂0.le)
      rw [hlY₂] at this; linarith
    have e5 : (E₂ : ℝ) * Real.log (lcmUpTo z : ℝ) ≤ 2 * lam2 * (6 * z) :=
      mul_le_mul e4 e3 (Real.log_nonneg (by exact_mod_cast hLz1)) (by linarith)
    have hzL : z = Lam ^ (3 / 4 * ν') := by rw [hz, hY₂L, hc₂]; ring_nf
    have hT10' := hT10 Lam h10
    have hT11' := hT11 Lam h11
    have hT12' := hT12 Lam h12
    have hYs : Y₂ ^ σ = Lam ^ s := by rw [hY₂L, hσc]
    have e6 : 2 * lam2 * (6 * z) ≤ Lam ^ s / 3 := by
      rw [hzL, hlam2]
      have h' := mul_le_mul_of_nonneg_right hT12' (Real.rpow_nonneg hLam0.le (3 / 4 * ν'))
      rw [← Real.rpow_add hLam0, show s - 3 / 4 * ν' + 3 / 4 * ν' = s by ring] at h'
      linarith
    rw [hYs]
    linarith
  have hctrl := hpow Y₂ hYp0 P M R (fun p hp => ⟨(hPp p hp).1, (hPp p hp).2.1, (hPp p hp).2.2.1⟩) hPN hM1 hPM
    hlogM (by rw [hY₂25]; exact hR1) (by rw [hY₂25]; exact hR2)
  obtain ⟨hCH, hκ, hD⟩ := hctrl
  rw [hlY₂] at hκ hD
  have hYs : Y₂ ^ σ = Lam ^ s := by rw [hY₂L, hσc]
  rw [hYs] at hD
  -- the passengers
  have hpass : ∀ p ∈ P₁, p.Prime ∧ Y₂ < p ∧ (p - 1) ∣ M ∧ ¬ p ∣ M := by
    intro p hp
    obtain ⟨hpp, hp55, -, hpdvd⟩ := hP₁p p hp
    refine ⟨hpp, lt_of_le_of_lt hY₂55 hp55, ?_, ?_⟩
    · rw [hMdef]; exact hpdvd.trans (dvd_mul_right _ _)
    · intro hdvd
      rw [hMdef] at hdvd
      rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h' | h'
      · rcases (Nat.Prime.dvd_mul hpp).1 h' with h'' | h''
        · have := Nat.le_of_dvd (by omega) h''
          have hle : (p : ℝ) ≤ h := by exact_mod_cast this
          have hh55 : (h : ℝ) < 0.55 * Y₁ := by
            refine lt_of_le_of_lt hhY ?_
            rw [hY₁, ← Real.exp_mul, show (0.55 : ℝ) * Real.exp L1 = Real.exp (Real.log 0.55 + L1) by
              rw [Real.exp_add, Real.exp_log (by norm_num)]]
            refine Real.exp_lt_exp.2 ?_
            have h' : 1 ≤ θ * (1 - ε') * L1 := by
              have := mul_le_mul_of_nonneg_left (show 1 / (θ * (1 - ε')) ≤ L1 by
                have : 0 ≤ 2 * (c₂ + μ) * Real.log Lam := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hlL.le
                have : 0 ≤ Real.log (max YG 1) := Real.log_nonneg (le_max_right _ _)
                linarith) hθε.le
              rwa [mul_one_div_cancel hθε.ne'] at this
            linarith
          linarith
        · have := prime_le_of_dvd_lcmUpTo hpp (by linarith) h''
          linarith
      · have h'' := Nat.Prime.dvd_of_dvd_pow hpp h'
        have := prime_le_of_dvd_lcmUpTo hpp hz0 h''
        linarith
  -- `2 m₁ ≤ n₁`
  have hn₁ : Real.exp (e₁ * L1) ≤ P₁.card := by
    have hexp : e₁ ≤ θ * (1 - 1 / (Real.log (Lam ^ μ) / Real.log (Real.log (Y₁ ^ θ))) - 3 * ε') := by
      rw [he₁]
      have hbpos : 0 < μ / (1 - a) := div_pos hμ0 h1a
      have h' := one_div_le_one_div_of_le hbpos hb₁
      rw [one_div_div μ (1 - a)] at h'
      have h'' := mul_le_mul_of_nonneg_left h' hθ0.le
      linarith
    calc Real.exp (e₁ * L1) = Y₁ ^ e₁ := by rw [Real.rpow_def_of_pos hY₁0, hlY₁, mul_comm]
      _ ≤ Y₁ ^ (θ * (1 - 1 / (Real.log (Lam ^ μ) / Real.log (Real.log (Y₁ ^ θ))) - 3 * ε')) :=
          Real.rpow_le_rpow_of_exponent_le (by rw [hY₁]; exact Real.one_le_exp hL1pos.le) hexp
      _ ≤ P₁.card := hP₁N
  have h2m : 2 * m₁ ≤ P₁.card := by
    have hT8' := hT8 Lam h8
    have hT9' := hT9 Lam h9
    rw [hpow0, mul_one] at hT9'
    have he4 : (0 : ℝ) ≤ e₁ / 4 := div_nonneg he0.le (by norm_num)
    have he0' : e₁ ≠ 0 := he0.ne'
    have a3 : b * Real.log Lam ≤ e₁ / 4 * Lam ^ (1 - b) := by
      have h' := mul_le_mul_of_nonneg_left hT8' he4
      have e : e₁ / 4 * (4 * b / e₁ * Real.log Lam) = b * Real.log Lam := by field_simp
      linarith
    have a4 : Real.log 2 ≤ e₁ / 4 * Lam ^ (1 - b) := by
      have h' := mul_le_mul_of_nonneg_left hT9' he4
      have e : e₁ / 4 * (4 * Real.log 2 / e₁) = Real.log 2 := by field_simp
      linarith
    have a5 := mul_le_mul_of_nonneg_left hL1lo he0.le
    have hk2 : 2 * (k : ℝ) ≤ Real.exp (e₁ * L1) := by
      calc 2 * (k : ℝ) ≤ 2 * Lam ^ b := by linarith
        _ = Real.exp (Real.log 2 + b * Real.log Lam) := by
            rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hLam0,
              mul_comm b]
        _ ≤ Real.exp (e₁ * L1) := Real.exp_le_exp.2 (by linarith)
    have : (2 * m₁ : ℝ) ≤ P₁.card := by linarith
    exact_mod_cast this
  -- the size, `λ(n) ≤ x^β`, and the count
  have hsize : Y₁ ^ m₁ * Y₂ ^ R ≤ x := by
    rw [hY₁, hY₂, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hL1m]
    rw [show Lam - R * lam2 + R * lam2 = Lam by ring, hLam, Real.exp_log hx0]
  have hWx : Lam ^ s + 7 * lam2 ^ 2 ≤ β * Real.log x := by
    have t13 := hT13 Lam h13
    have t14 := hT14 Lam h14
    rw [Real.rpow_one] at t13 t14
    have hl2 : lam2 ^ 2 ≤ Lam ^ (1 / 2 : ℝ) := by
      have := pow_le_pow_left₀ hlam2pos.le hlam2q 2
      have e : (Lam ^ q) ^ 2 = Lam ^ (2 * q) := by
        rw [← Real.rpow_natCast (Lam ^ q) 2, ← Real.rpow_mul hLam0.le]; congr 1; push_cast; ring
      rw [e] at this
      exact le_trans this (mono _ _ (by rw [hq]; linarith))
    rw [← hLam]
    have e1 : 2 / β * Lam ^ s = 2 * Lam ^ s / β := by ring
    have e2 : 14 / β * Lam ^ (1 / 2 : ℝ) = 14 * Lam ^ (1 / 2 : ℝ) / β := by ring
    rw [e1, div_le_iff₀ hβ] at t13
    rw [e2, div_le_iff₀ hβ] at t14
    linarith
  have hcnt := hcount Y₂ (Y₂ ^ (-(1 / 100 : ℝ))) P M R hCH P₁ m₁ hpass hm₁1 h2m x β Y₁ (7 * lam2)
    (Lam ^ s + 7 * lam2 ^ 2) (fun p hp => (hP₁p p hp).2.2.1) hsize hκ hD hWx
  rw [hm₁R] at hcnt
  have hF := hfin Lam hΛf k R lam2 (Lam ^ s) hk1r hkb hR1' hR2 hlam2pos.le
    (by have := Real.rpow_nonneg hLam0.le q; linarith)
    (by have := Real.rpow_nonneg hLam0.le s; linarith)
  have hn₁0 : (0 : ℝ) < P₁.card := lt_of_lt_of_le (Real.exp_pos _) hn₁
  have hlogn₁ : e₁ * L1 ≤ Real.log P₁.card := by
    have := Real.log_le_log (Real.exp_pos _) hn₁; rwa [Real.log_exp] at this
  have hmlog : e₁ * (Lam - R * lam2) - k * Real.log (2 * k) ≤ m₁ * Real.log (P₁.card / (2 * m₁)) := by
    rw [Real.log_div hn₁0.ne' (mul_pos two_pos hm₁0).ne', mul_sub]
    have a1 : (m₁ : ℝ) * (e₁ * L1) ≤ m₁ * Real.log P₁.card := mul_le_mul_of_nonneg_left hlogn₁ hm₁0.le
    have a2 : (m₁ : ℝ) * Real.log (2 * m₁) ≤ k * Real.log (2 * k) :=
      mul_le_mul hm₁k (Real.log_le_log (mul_pos two_pos hm₁0) (by linarith))
        (Real.log_nonneg (by linarith)) (by linarith)
    have a3 : (m₁ : ℝ) * (e₁ * L1) = e₁ * (Lam - R * lam2) := by rw [← hL1m]; ring
    linarith
  calc x ^ E = Real.exp (E * Lam) := by rw [Real.rpow_def_of_pos hx0, hLam, mul_comm]
    _ ≤ carmichaelCountFlat k x β := le_trans (Real.exp_le_exp.2 (by linarith)) hcnt
