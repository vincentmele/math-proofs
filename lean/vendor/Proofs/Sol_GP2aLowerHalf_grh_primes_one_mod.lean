/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.grh_primes_one_mod`, Prove2Me theorem 0743545c-1f3d-5905-a828-cfe987a80c61
  https://prove2.me/theorems/0743545c-1f3d-5905-a828-cfe987a80c61
Submission e9ef8f00-91f0-48be-91e3-7d680cacd036 by vincentmele,
  submitted 2026-12-27 13:07 UTC, accepted 2026-12-27 13:11 UTC.
Statement by vincentmele, published 2026-12-27 02:18 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_grh_primes_one_mod`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_grh_prime_sum

open MeasureTheory Set

namespace GP2aLowerHalf

private theorem p244e_bump : ∃ u : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ioi 0 ∧
    (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ x, 0.6 ≤ x → x ≤ 0.9 → u x = 1) ∧
    (∀ x, u x ≠ 0 → 0.55 < x ∧ x < 0.95) := by
  let f : ContDiffBump (0.75 : ℝ) := ⟨0.15, 0.2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun x => ⟨f.nonneg, f.le_one⟩, ?_, ?_⟩
  · rw [f.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    show 0 < x
    have : f.rOut = 0.2 := rfl
    rw [this] at hx
    norm_num at hx
    linarith [hx.1]
  · intro x h1 h2
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have : f.rIn = 0.15 := rfl
    rw [this]
    constructor <;> norm_num <;> linarith
  · intro x hx
    have : x ∈ Function.support f := hx
    rw [f.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at this
    have h : f.rOut = 0.2 := rfl
    rw [h] at this
    constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]

private theorem p244e_bump_int (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u)
    (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, 0.6 ≤ x → x ≤ 0.9 → u x = 1) :
    0.3 ≤ ∫ v in Ioi (0 : ℝ), u v := by
  have hcont : Continuous u := hu.continuous
  have hint : Integrable u := hcont.integrable_of_hasCompactSupport hc
  have hsub : Icc (0.6 : ℝ) 0.9 ⊆ Ioi 0 := fun x hx => by
    show 0 < x; linarith [hx.1]
  calc (0.3 : ℝ) = ∫ v in Icc (0.6 : ℝ) 0.9, u v := by
        rw [setIntegral_congr_fun measurableSet_Icc (fun x hx => h1 x hx.1 hx.2)]
        simp; norm_num
    _ ≤ ∫ v in Ioi (0 : ℝ), u v :=
        setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall h0)
          (Filter.Eventually.of_forall hsub)

private theorem p244e_tsum_eq (f : ℕ → ℂ) (N : ℕ) (hf : ∀ n, N ≤ n → f n = 0) :
    ∑' p : Nat.Primes, f (p : ℕ) = ∑ n ∈ (Finset.range N).filter Nat.Prime, f n := by
  have h1 : ∑' p : Nat.Primes, f (p : ℕ) =
      ∑ p ∈ ((Finset.range N).subtype Nat.Prime : Finset Nat.Primes), f (p : ℕ) := by
    apply tsum_eq_sum
    intro p hp
    apply hf
    by_contra hlt
    apply hp
    exact Finset.mem_subtype.2 (by simpa using not_le.1 hlt)
  rw [h1]
  exact Finset.sum_subtype_eq_sum_filter f

/-- orthogonality: the sum of the prime sums over all characters modulo `d` -/
private theorem p244e_orth (u : ℝ → ℝ) (Y : ℝ) (d N : ℕ) [NeZero d]
    (hN : ∀ n : ℕ, N ≤ n → u ((n : ℝ) / Y) = 0) :
    ∑ χ : DirichletCharacter ℂ d,
        (∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod d)) =
      (((d.totient : ℝ) * ∑ n ∈ (Finset.range N).filter Nat.Prime,
          (if ((n : ℕ) : ZMod d) = 1 then u ((n : ℝ) / Y) * Real.log n else 0) : ℝ) : ℂ) := by
  have hz : ∀ χ : DirichletCharacter ℂ d,
      ∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod d) =
        ∑ n ∈ (Finset.range N).filter Nat.Prime,
          ((u ((n : ℝ) / Y) * Real.log n : ℝ) : ℂ) * χ (n : ZMod d) := by
    intro χ
    exact p244e_tsum_eq (fun n => ((u ((n : ℝ) / Y) * Real.log n : ℝ) : ℂ) * χ (n : ZMod d)) N
      (fun n hn => by simp [hN n hn])
  simp only [hz]
  rw [Finset.sum_comm]
  have h2 : ∀ n ∈ (Finset.range N).filter Nat.Prime,
      ∑ χ : DirichletCharacter ℂ d, ((u ((n : ℝ) / Y) * Real.log n : ℝ) : ℂ) * χ (n : ZMod d) =
        (((d.totient : ℝ) * (if ((n : ℕ) : ZMod d) = 1 then u ((n : ℝ) / Y) * Real.log n else 0) : ℝ) : ℂ) := by
    intro n _
    rw [← Finset.mul_sum, DirichletCharacter.sum_characters_eq]
    split_ifs
    · push_cast; ring
    · simp
  rw [Finset.sum_congr rfl h2, ← Complex.ofReal_sum, ← Finset.mul_sum]

/-- the core inequality: orthogonality plus the bounds of `grh_prime_sum` -/
private theorem p244e_core (u : ℝ → ℝ) (hsupp : ∀ x, u x ≠ 0 → 0.55 < x ∧ x < 0.95)
    (C : ℝ)
    (hC : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℝ), Real.exp 4 ≤ Y →
      ‖(∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod q)) -
          (if χ = 1 then (((∫ v in Set.Ioi (0 : ℝ), u v) * Y : ℝ) : ℂ) else 0)‖ ≤
        C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * q))
    (Y : ℝ) (hY : Real.exp 4 ≤ Y) (d : ℕ) (hd1 : 1 ≤ d) :
    (∫ v in Set.Ioi (0 : ℝ), u v) * Y -
        (d.totient : ℝ) * (C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * d)) ≤
      (d.totient : ℝ) * ∑ n ∈ (Finset.range ⌈Y⌉₊).filter Nat.Prime,
          (if ((n : ℕ) : ZMod d) = 1 then u ((n : ℝ) / Y) * Real.log n else 0) := by
  haveI : NeZero d := ⟨by omega⟩
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hN : ∀ n : ℕ, ⌈Y⌉₊ ≤ n → u ((n : ℝ) / Y) = 0 := by
    intro n hn
    by_contra hne
    have h1 := (hsupp _ hne).2
    have h2 : Y ≤ (n : ℝ) := (Nat.le_ceil Y).trans (by exact_mod_cast hn)
    have : 1 ≤ (n : ℝ) / Y := by rw [le_div_iff₀ hY0]; linarith
    linarith
  have horth := p244e_orth u Y d ⌈Y⌉₊ hN
  set E : ℝ := C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * d) with hE
  set g : DirichletCharacter ℂ d → ℂ := fun χ =>
    ∑' p : Nat.Primes, ((u ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ) * χ ((p : ℕ) : ZMod d) with hg
  have hre : ∑ χ : DirichletCharacter ℂ d, (g χ).re = (d.totient : ℝ) * ∑ n ∈ (Finset.range ⌈Y⌉₊).filter Nat.Prime,
          (if ((n : ℕ) : ZMod d) = 1 then u ((n : ℝ) / Y) * Real.log n else 0) := by
    have h := congrArg Complex.re horth
    rw [Complex.re_sum, Complex.ofReal_re] at h
    exact h
  have hone : (∫ v in Set.Ioi (0 : ℝ), u v) * Y - E ≤ (g 1).re := by
    have h := hC d 1 Y hY
    rw [if_pos rfl] at h
    have h2 := Complex.abs_re_le_norm ((g 1) - (((∫ v in Set.Ioi (0 : ℝ), u v) * Y : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    have h3 := (abs_le.1 (h2.trans h)).2
    have h4 := (abs_le.1 (h2.trans h)).1
    linarith
  have hother : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, -E ≤ (g χ).re := by
    intro χ hχ
    have hne : χ ≠ 1 := (Finset.mem_erase.1 hχ).1
    have h := hC d χ Y hY
    rw [if_neg hne, sub_zero] at h
    have h2 := Complex.abs_re_le_norm (g χ)
    linarith [(abs_le.1 (h2.trans h)).1]
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card = d.totient - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hphi : 1 ≤ d.totient := Nat.totient_pos.2 (by omega)
  have hsum : ((d.totient : ℝ) - 1) * (-E) ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, (g χ).re := by
    have h := Finset.sum_le_sum hother
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h
    have : ((d.totient - 1 : ℕ) : ℝ) = (d.totient : ℝ) - 1 := by
      rw [Nat.cast_sub hphi]; simp
    rw [this] at h
    exact h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d))] at hre
  linarith


private theorem p244e_grh_main (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) :
    ∃ Yθ : ℝ, ∀ Y : ℝ, Yθ ≤ Y → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ →
      0.29 * Y / ((d : ℝ) * Real.log Y) ≤
        ({p : ℕ | p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) < 0.95 * Y ∧ p ≡ 1 [MOD d]}.ncard : ℝ) := by
  obtain ⟨u, hu, hcs, hts, hbd, hone, hsupp⟩ := p244e_bump
  have hI := p244e_bump_int u hu hcs (fun x => (hbd x).1) hone
  obtain ⟨C, hC⟩ := ABCarmichael.grh_prime_sum hGRH u hu hcs hts
  have hs : (0 : ℝ) < 1 / 2 - θ := by linarith
  have hlit := isLittleO_log_rpow_rpow_atTop (3 : ℝ) hs
  have hc : (0 : ℝ) < 1 / (100 * (|C| + 1)) := by positivity
  have hev := hlit.def hc
  obtain ⟨Y1, hY1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max (Real.exp 4) (max Y1 1), ?_⟩
  intro Y hY d hd1 hdY
  have hYe : Real.exp 4 ≤ Y := (le_max_left _ _).trans hY
  have hYY1 : Y1 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hYe
  have hlogY : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos _) hYe
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log Y := by linarith
  have hY1' : 1 ≤ Y := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  -- the error term
  have hbound := hY1 Y hYY1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hbound
  rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast] at hbound
  -- log (3d) ≤ log Y
  have hYhalf : Real.exp 2 ≤ Y ^ (1 - θ) := by
    have h1 : Y ^ (1 - θ) ≥ Y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1' (by linarith)
    have h2 : Real.exp 2 ≤ Y ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.le_sqrt_of_sq_le
      rw [← Real.exp_nat_mul]
      push_cast
      calc Real.exp (2 * 2) = Real.exp 4 := by norm_num
        _ ≤ Y := hYe
    linarith
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have h3d : 3 * (d : ℝ) ≤ Y := by
    have h1 : (d : ℝ) * Y ^ (1 - θ) ≤ Y := by
      calc (d : ℝ) * Y ^ (1 - θ) ≤ Y ^ θ * Y ^ (1 - θ) := by gcongr
        _ = Y := by rw [← Real.rpow_add hY0]; simp
    nlinarith
  have hlog3d : Real.log (3 * d) ≤ Real.log Y := Real.log_le_log (by positivity) h3d
  have hlog3d0 : 0 ≤ Real.log (3 * (d : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith)
  -- the core
  have hcore := p244e_core u hsupp C hC Y hYe d hd1
  set T : ℝ := ∑ n ∈ (Finset.range ⌈Y⌉₊).filter Nat.Prime,
      (if ((n : ℕ) : ZMod d) = 1 then u ((n : ℝ) / Y) * Real.log n else 0) with hT
  have hphi1 : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hphid : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  set E' : ℝ := C * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * d) with hE'
  have hE'abs : |E'| ≤ |C| * Real.sqrt Y * (Real.log Y) ^ 3 := by
    have e1 : |E'| = |C| * Real.sqrt Y * (Real.log Y) ^ 2 * Real.log (3 * d) := by
      rw [hE', abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg hlog3d0, abs_of_nonneg (sq_nonneg (Real.log Y))]
    rw [e1]
    have h0 : 0 ≤ |C| * Real.sqrt Y * Real.log Y ^ 2 := by positivity
    calc |C| * Real.sqrt Y * Real.log Y ^ 2 * Real.log (3 * d)
        ≤ |C| * Real.sqrt Y * Real.log Y ^ 2 * Real.log Y := mul_le_mul_of_nonneg_left hlog3d h0
      _ = _ := by ring
  have hsmall : |C| * Real.sqrt Y * (Real.log Y) ^ 3 ≤ 0.01 * (Y / d) := by
    have h1 : Real.log Y ^ 3 ≤ 1 / (100 * (|C| + 1)) * Y ^ (1 / 2 - θ) := hbound
    have h2 : Y / d ≥ Y ^ (1 - θ) := by
      rw [ge_iff_le, le_div_iff₀ hd0]
      calc Y ^ (1 - θ) * d ≤ Y ^ (1 - θ) * Y ^ θ := by gcongr
        _ = Y := by rw [← Real.rpow_add hY0]; simp
    have h3 : Real.sqrt Y * Y ^ (1 / 2 - θ) = Y ^ (1 - θ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]; congr 1; ring
    have hCn : 0 ≤ |C| := abs_nonneg _
    have h4 : |C| * Real.sqrt Y * (Real.log Y) ^ 3 ≤
        |C| * Real.sqrt Y * (1 / (100 * (|C| + 1)) * Y ^ (1 / 2 - θ)) := by gcongr
    have h5 : |C| * Real.sqrt Y * (1 / (100 * (|C| + 1)) * Y ^ (1 / 2 - θ)) =
        |C| / (100 * (|C| + 1)) * (Real.sqrt Y * Y ^ (1 / 2 - θ)) := by ring
    have h6 : |C| / (100 * (|C| + 1)) ≤ 0.01 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc |C| * Real.sqrt Y * (Real.log Y) ^ 3
        ≤ |C| / (100 * (|C| + 1)) * (Real.sqrt Y * Y ^ (1 / 2 - θ)) := h5 ▸ h4
      _ = |C| / (100 * (|C| + 1)) * Y ^ (1 - θ) := by rw [h3]
      _ ≤ 0.01 * Y ^ (1 - θ) := by gcongr
      _ ≤ 0.01 * (Y / d) := by gcongr
  -- T is large
  have hTlarge : 0.29 * Y / d ≤ T := by
    have hI3 : 0.3 * Y ≤ (∫ v in Set.Ioi (0 : ℝ), u v) * Y := by gcongr
    have hE'le : (d.totient : ℝ) * E' ≤ (d.totient : ℝ) * (0.01 * (Y / d)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact (le_abs_self E').trans (hE'abs.trans hsmall)
    have h1 : 0.3 * Y - (d.totient : ℝ) * (0.01 * (Y / d)) ≤ (d.totient : ℝ) * T := by
      have := hcore
      linarith
    have hYd : 0 ≤ Y / d := by positivity
    have h2 : (d.totient : ℝ) * (0.01 * (Y / d)) ≤ d * (0.01 * (Y / d)) := by gcongr
    have h3 : (d : ℝ) * (0.01 * (Y / d)) = 0.01 * Y := by field_simp
    have h4 : 0.29 * Y ≤ (d.totient : ℝ) * T := by linarith
    -- T ≥ 0.29 Y / φ ≥ 0.29 Y / d
    have hTnn : 0 ≤ T := by
      rw [hT]
      apply Finset.sum_nonneg
      intro n _
      split_ifs
      · exact mul_nonneg (hbd _).1 (Real.log_nonneg (by
          have : 1 ≤ n := by exact_mod_cast (Nat.Prime.one_lt (by
            exact (Finset.mem_filter.1 ‹_›).2)).le
          exact_mod_cast this))
      · exact le_rfl
    rw [div_le_iff₀ hd0]
    calc 0.29 * Y ≤ (d.totient : ℝ) * T := h4
      _ ≤ d * T := mul_le_mul_of_nonneg_right hphid hTnn
      _ = T * d := by ring
  -- from T to the count
  set Fs : Finset ℕ := ((Finset.range ⌈Y⌉₊).filter Nat.Prime).filter
      (fun n => 0.55 * Y < n ∧ (n : ℝ) < 0.95 * Y ∧ n ≡ 1 [MOD d]) with hFs
  have hset : {p : ℕ | p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) < 0.95 * Y ∧ p ≡ 1 [MOD d]} = (Fs : Set ℕ) := by
    ext p
    rw [Set.mem_setOf_eq, Finset.mem_coe, hFs, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, h1, h2, h3⟩
      refine ⟨⟨?_, hp⟩, h1, h2, h3⟩
      have : (p : ℝ) < ⌈Y⌉₊ := by
        have := Nat.le_ceil Y; linarith
      exact_mod_cast this
    · rintro ⟨⟨_, hp⟩, h1, h2, h3⟩
      exact ⟨hp, h1, h2, h3⟩
  have hcnt : T ≤ (Fs.card : ℝ) * Real.log Y := by
    have hterm : ∀ n ∈ (Finset.range ⌈Y⌉₊).filter Nat.Prime,
        (if ((n : ℕ) : ZMod d) = 1 then u ((n : ℝ) / Y) * Real.log n else 0) ≤
          (if n ∈ Fs then Real.log Y else 0) := by
      intro n hn
      have hnp : n.Prime := (Finset.mem_filter.1 hn).2
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnp.one_lt.le
      by_cases hz : ((n : ℕ) : ZMod d) = 1
      · rw [if_pos hz]
        by_cases hu0 : u ((n : ℝ) / Y) = 0
        · rw [hu0, zero_mul]
          split_ifs
          · exact hlogpos.le
          · exact le_rfl
        · obtain ⟨h1, h2⟩ := hsupp _ hu0
          have hlo : 0.55 * Y < n := by
            rw [lt_div_iff₀ hY0] at h1; linarith
          have hhi : (n : ℝ) < 0.95 * Y := by
            rw [div_lt_iff₀ hY0] at h2; linarith
          have hmod : n ≡ 1 [MOD d] := by
            have := (ZMod.natCast_eq_natCast_iff n 1 d).1 (by simpa using hz)
            exact this
          have hmem : n ∈ Fs := by
            rw [hFs, Finset.mem_filter]
            exact ⟨hn, hlo, hhi, hmod⟩
          rw [if_pos hmem]
          have hnY : Real.log n ≤ Real.log Y :=
            Real.log_le_log (by linarith) (by linarith)
          calc u ((n : ℝ) / Y) * Real.log n ≤ 1 * Real.log Y :=
                mul_le_mul (hbd _).2 hnY (Real.log_nonneg hn1) zero_le_one
            _ = Real.log Y := one_mul _
      · rw [if_neg hz]
        split_ifs
        · exact hlogpos.le
        · exact le_rfl
    have h1 := Finset.sum_le_sum hterm
    have h2 : ∑ n ∈ (Finset.range ⌈Y⌉₊).filter Nat.Prime, (if n ∈ Fs then Real.log Y else 0) =
        (Fs.card : ℝ) * Real.log Y := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
    rw [hT]
    exact h1.trans h2.le
  rw [hset, Set.ncard_coe_finset]
  calc 0.29 * Y / (d * Real.log Y) = (0.29 * Y / d) / Real.log Y := by field_simp
    _ ≤ T / Real.log Y := by gcongr
    _ ≤ (Fs.card : ℝ) := by
      rw [div_le_iff₀ hlogpos]; exact hcnt

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_grh_primes_one_mod (hGRH : ABCarmichael.GRHStatement) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) :
    ∃ Yθ : ℝ, ∀ Y : ℝ, Yθ ≤ Y → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y ^ θ →
      0.29 * Y / ((d : ℝ) * Real.log Y) ≤
        ({p : ℕ | p.Prime ∧ 0.55 * Y < p ∧ (p : ℝ) < 0.95 * Y ∧ p ≡ 1 [MOD d]}.ncard : ℝ) :=
  p244e_grh_main hGRH θ hθ₀ hθ₁
