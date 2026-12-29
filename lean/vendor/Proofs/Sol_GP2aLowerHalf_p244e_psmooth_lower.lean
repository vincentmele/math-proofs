/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `GP2aLowerHalf.p244e_psmooth_lower`, Prove2Me theorem d56a4248-98fb-5562-b49f-4a875da786ac
  https://prove2.me/theorems/d56a4248-98fb-5562-b49f-4a875da786ac
Submission 10ab6b72-980e-40ef-a75c-7fa09ea52d8b by vincentmele,
  submitted 2026-12-27 13:09 UTC, accepted 2026-12-27 13:11 UTC.
Statement by vincentmele, published 2026-12-27 12:57 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 13:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_GP2aLowerHalf_p244e_psmooth_lower`;
  15 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Definitions.Def_GP2aLowerHalf
import Definitions.Def_GP2aLowerHalfV2

namespace GP2aLowerHalf

private theorem p244e_prod_fact (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (p : ℕ) (hp : p ∈ S) :
    (∏ q ∈ S, q).factorization p = 1 := by
  have hne : ∀ q ∈ S, q ≠ 0 := fun q hq => (hS q hq).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  have : ∀ q ∈ S, (q.factorization) p = if q = p then 1 else 0 := by
    intro q hq
    rw [(hS q hq).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' S p (fun _ => 1), if_pos hp]

private theorem p244e_choose_le_psistar (x y : ℝ) (hy : 1 ≤ y) (k : ℕ) (hk : y ^ k ≤ x) :
    (((⌊y⌋₊ + 1).primesBelow.card).choose k) ≤ PsiStar x y := by
  set Pr := (⌊y⌋₊ + 1).primesBelow with hPr
  have hy0 : 0 < y := by linarith
  have hcard : (Pr.powersetCard k).card = Pr.card.choose k := Finset.card_powersetCard k Pr
  rw [← hcard]
  unfold PsiStar
  have hPrime : ∀ S ∈ Pr.powersetCard k, ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y := by
    intro S hS p hp
    rw [Finset.mem_powersetCard] at hS
    have hp' := hS.1 hp
    rw [hPr, Nat.mem_primesBelow] at hp'
    refine ⟨hp'.2, ?_⟩
    have : p ≤ ⌊y⌋₊ := by have := hp'.1; omega
    exact (Nat.cast_le.2 this).trans (Nat.floor_le hy0.le)
  apply Finset.card_le_card_of_injOn (fun S => ∏ p ∈ S, p)
  · intro S hS
    have hS' : S ∈ Pr.powersetCard k := hS
    have hSk : S.card = k := (Finset.mem_powersetCard.1 hS').2
    have hpr := hPrime S hS'
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq]
    have hprodpos : 1 ≤ ∏ p ∈ S, p :=
      Finset.one_le_prod' (fun p hp => (hpr p hp).1.one_lt.le)
    have hprodle : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ x := by
      push_cast
      calc ∏ p ∈ S, (p : ℝ) ≤ ∏ p ∈ S, y :=
            Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hp => (hpr p hp).2)
        _ = y ^ k := by rw [Finset.prod_const, hSk]
        _ ≤ x := hk
    refine ⟨⟨hprodpos, Nat.le_floor hprodle⟩, ?_⟩
    -- the prime power part
    have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod (fun p hp => (hpr p hp).1)
    unfold primePowerPart
    have hsup : ((∏ p ∈ S, p).primeFactors.sup fun p => p ^ (∏ p ∈ S, p).factorization p) ≤ ⌊y⌋₊ := by
      apply Finset.sup_le
      intro p hp
      rw [hpf] at hp
      rw [p244e_prod_fact S (fun p hp => (hpr p hp).1) p hp, pow_one]
      exact Nat.le_floor (hpr p hp).2
    have hmax : max 1 ((∏ p ∈ S, p).primeFactors.sup fun p => p ^ (∏ p ∈ S, p).factorization p) ≤ ⌊y⌋₊ :=
      max_le (Nat.le_floor (by simpa using hy)) hsup
    exact (Nat.cast_le.2 hmax).trans (Nat.floor_le hy0.le)
  · intro S hS S' hS' h
    have hS1 := hPrime S hS
    have hS2 := hPrime S' hS'
    have e1 : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod (fun p hp => (hS1 p hp).1)
    have e2 : (∏ p ∈ S', p).primeFactors = S' := Nat.primeFactors_prod (fun p hp => (hS2 p hp).1)
    simp only at h
    rw [← e1, ← e2, h]

private theorem p244e_exp_ge (t : ℝ) (ht : 0 ≤ t) : (t / 2) ^ 2 ≤ Real.exp t := by
  have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp _
  have h2 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2]
  have h3 : t / 2 ≤ Real.exp (t / 2) := by linarith
  have h0 : 0 ≤ t / 2 := by linarith
  exact pow_le_pow_left₀ h0 h3 2

private theorem p244e_pi_ge (Y : ℝ) (hY : 144 ≤ Y) :
    Y / (2 * Real.log Y) ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) := by
  have hY1 : 1 < Y := by linarith
  have hlogpos : 0 < Real.log Y := Real.log_pos hY1
  refine le_trans ?_ (Chebyshev.pi_ge' hY1)
  rw [show Y / (2 * Real.log Y) = (Y / 2) / Real.log Y by field_simp]
  apply div_le_div_of_nonneg_right _ hlogpos.le
  have hs : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt (by linarith)
  have hs12 : 12 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have h12 : 12 * Real.sqrt Y ≤ Y := by nlinarith
  have hlog : Real.log Y ≤ 2 * Real.sqrt Y - 2 := by
    have h1 : Real.log (Real.sqrt Y) = Real.log Y / 2 := Real.log_sqrt (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < Y))
    linarith
  have hlogY2 : Real.log (Y + 2) ≤ Real.log 2 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have h3 : (Y - 1) * 0.6931471803 ≤ (Y - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left l2a.le (by linarith)
  linarith


private theorem p244e_pi_card (y : ℝ) (hy : 144 ≤ y) :
    y / (2 * Real.log y) ≤ (((⌊y⌋₊ + 1).primesBelow.card : ℕ) : ℝ) := by
  have h := p244e_pi_ge y hy
  have e : ((⌊y⌋₊ + 1).primesBelow.card : ℕ) = Nat.primeCounting ⌊y⌋₊ := by
    rw [Nat.primesBelow_card_eq_primeCounting']; rfl
  rw [e]; exact h

private theorem p244e_choose_lb (N k : ℕ) (hk : 1 ≤ k) (hN : 2 * k ≤ N) :
    ((N : ℝ) / (2 * k)) ^ k ≤ (N.choose k : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) k N
  refine le_trans ?_ h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : ((Nat.factorial k : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hfac0 : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hsub : (N : ℝ) / 2 ≤ ((N + 1 - k : ℕ) : ℝ) := by
    have : ((N + 1 - k : ℕ) : ℝ) = (N : ℝ) + 1 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    have : (2 * k : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  calc ((N : ℝ) / (2 * k)) ^ k = ((N : ℝ) / 2) ^ k / (k : ℝ) ^ k := by
        rw [← div_pow, div_div]
    _ ≤ ((N + 1 - k : ℕ) : ℝ) ^ k / (k : ℝ) ^ k := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hsub k
    _ ≤ ((N + 1 - k : ℕ) : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hfac0 hfac

private theorem p244e_lower_exp (lam L u δ A lu : ℝ) (hL : u * L = lam) (hA : 0 ≤ A) (hlu : 0 ≤ lu)
    (hfin : L + u * A ≤ δ * u * lu) :
    lam - (1 + δ) * u * lu ≤ (u - 1) * (L - (A + lu)) := by
  have e : (u - 1) * (L - (A + lu)) = lam - L - (u - 1) * A - (u - 1) * lu := by
    rw [← hL]; ring
  rw [e]
  nlinarith

private theorem p244e_lower_core (δ : ℝ) (x y : ℝ) (hx : 1 ≤ x) (hy144 : 144 ≤ y) (h4 : 4 * Real.log x ≤ y)
    (hu1 : 1 ≤ Real.log x / Real.log y)
    (hfin : Real.log y + (Real.log x / Real.log y) * (Real.log 4 + Real.log (Real.log y)) ≤
      δ * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y)) :
    x * Real.exp (-((1 + δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) ≤
      (PsiStar x y : ℝ) := by
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = Real.log x := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log y := ⟨_, rfl⟩
  rw [← hlamdef] at hu1 hfin h4 ⊢
  rw [← hLdef] at hu1 hfin ⊢
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hL1 : 1 ≤ L := by
    have : Real.log 144 ≤ Real.log y := Real.log_le_log (by norm_num) hy144
    have h144 : (1 : ℝ) ≤ Real.log 144 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    rw [hLdef]; linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = lam / L := ⟨_, rfl⟩
  rw [← hudef] at hu1 hfin ⊢
  have huL : u * L = lam := by rw [hudef]; field_simp
  have hu0 : 0 < u := by linarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlam0 : 0 < lam := by rw [← huL]; positivity
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = ⌊u⌋₊ := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by rw [hkdef]; exact Nat.le_floor (by simpa using hu1)
  have hku : (k : ℝ) ≤ u := by rw [hkdef]; exact Nat.floor_le hu0.le
  have hku' : u - 1 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one u
    rw [← hkdef] at this; linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  -- y^k ≤ x
  have hyk : y ^ k ≤ x := by
    have h1 : Real.log (y ^ k) ≤ Real.log x := by
      rw [Real.log_pow, ← hLdef, ← hlamdef]
      calc (k : ℝ) * L ≤ u * L := mul_le_mul_of_nonneg_right hku hL0.le
        _ = lam := huL
    exact (Real.log_le_log_iff (by positivity) hx0).1 h1
  have hc := p244e_choose_le_psistar x y (by linarith) k hyk
  -- the number of primes
  set N := (⌊y⌋₊ + 1).primesBelow.card with hN
  have hpi := p244e_pi_card y hy144
  have hy4 : 4 * u * L ≤ y := by rw [mul_assoc, huL]; linarith
  have hN2 : 2 * (k : ℝ) ≤ (N : ℝ) := by
    have : 2 * u ≤ y / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [← hLdef] at hpi
    linarith
  have hN2' : 2 * k ≤ N := by exact_mod_cast hN2
  have hcl := p244e_choose_lb N k hk1 hN2'
  -- q = y / (4 L u)
  set q : ℝ := y / (4 * L * u) with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ (by positivity)]; nlinarith
  have hqN : q ≤ (N : ℝ) / (2 * k) := by
    rw [hq]
    have h1 : y / (2 * L) ≤ N := by rw [← hLdef] at hpi; exact hpi
    calc y / (4 * L * u) ≤ y / (4 * L * k) :=
          div_le_div_of_nonneg_left hy0.le (by positivity) (by nlinarith)
      _ = (y / (2 * L)) / (2 * k) := by field_simp; ring
      _ ≤ (N : ℝ) / (2 * k) := div_le_div_of_nonneg_right h1 (by positivity)
  have hqk : q ^ (u - 1) ≤ q ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 hku'
  have hqk2 : q ^ (k : ℝ) = q ^ k := Real.rpow_natCast q k
  have hqk3 : q ^ k ≤ ((N : ℝ) / (2 * k)) ^ k := pow_le_pow_left₀ (by linarith) hqN k
  have hq0 : 0 < q := by linarith
  have hlogq : Real.log q = L - (Real.log 4 + Real.log L + Real.log u) := by
    rw [hq, Real.log_div hy0.ne' (by positivity), Real.log_mul (by positivity) hu0.ne',
      Real.log_mul (by norm_num) hL0.ne', hLdef]
  have hqexp : q ^ (u - 1) = Real.exp ((u - 1) * (L - ((Real.log 4 + Real.log L) + Real.log u))) := by
    rw [Real.rpow_def_of_pos hq0, mul_comm, hlogq]
  have hA : 0 ≤ Real.log 4 + Real.log L := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log L := Real.log_nonneg hL1
    linarith
  have hexp := p244e_lower_exp lam L u δ (Real.log 4 + Real.log L) (Real.log u) huL hA hlu hfin
  have hfinal : x * Real.exp (-((1 + δ) * u * Real.log u)) ≤ Real.exp ((u - 1) * (L - ((Real.log 4 + Real.log L) + Real.log u))) := by
    have hxe : x = Real.exp lam := by rw [hlamdef, Real.exp_log hx0]
    rw [hxe, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  calc _ ≤ _ := hfinal
    _ = q ^ (u - 1) := hqexp.symm
    _ ≤ q ^ k := hqk.trans hqk2.le
    _ ≤ ((N : ℝ) / (2 * k)) ^ k := hqk3
    _ ≤ (N.choose k : ℝ) := hcl
    _ ≤ (PsiStar x y : ℝ) := by exact_mod_cast hc

private theorem p244e_L_bounds (lam b₁ b₂ y : ℝ) (hlam : Real.exp 1 ≤ lam) (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂)
    (hy1 : lam ^ b₁ ≤ y) (hy2 : y ≤ lam ^ b₂) :
    2 ≤ y ∧ b₁ * Real.log lam ≤ Real.log y ∧ Real.log y ≤ b₂ * Real.log lam ∧ 1 ≤ Real.log y := by
  have hlam0 : 0 < lam := lt_of_lt_of_le (Real.exp_pos _) hlam
  have hlam1 : 1 ≤ lam := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hll : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]; exact hlam
  have hy2' : lam ≤ y := by
    calc lam = lam ^ (1 : ℝ) := (Real.rpow_one lam).symm
      _ ≤ lam ^ b₁ := Real.rpow_le_rpow_of_exponent_le hlam1 hb₁.le
      _ ≤ y := hy1
  have hy0 : 0 < y := by linarith
  have hL1 : b₁ * Real.log lam ≤ Real.log y := by
    rw [← Real.log_rpow hlam0]; exact Real.log_le_log (by positivity) hy1
  refine ⟨by linarith [Real.exp_one_gt_d9], hL1, ?_, ?_⟩
  · rw [← Real.log_rpow hlam0]; exact Real.log_le_log hy0 hy2
  · nlinarith

private theorem p244e_log_small (c δ : ℝ) (hδ : 0 < δ) : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t → Real.log t + c ≤ δ * t := by
  have h := (Real.isLittleO_log_id_atTop).def (show 0 < δ / 2 by positivity)
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max T1 1) (2 * |c| / δ + 1), by positivity, ?_⟩
  intro t ht
  have h1 : T1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h2 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have h3 : 2 * |c| / δ + 1 ≤ t := (le_max_right _ _).trans ht
  have h4 := hT1 t h1
  simp only [id, Real.norm_eq_abs] at h4
  have h5 : Real.log t ≤ δ / 2 * t := by
    have h6 := le_abs_self (Real.log t)
    have h7 : |t| = t := abs_of_nonneg (by linarith)
    rw [h7] at h4
    linarith
  have h6 : c ≤ δ / 2 * t := by
    have h7 : 2 * |c| / δ ≤ t := by linarith
    rw [div_le_iff₀ hδ] at h7
    have := le_abs_self c
    nlinarith
  linarith

private theorem p244e_rpow_ge (κ K : ℝ) (hκ : 0 < κ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → K ≤ Y ^ κ := by
  refine ⟨max 1 (|K| ^ (1 / κ)), le_max_left _ _, fun Y hY => ?_⟩
  have h1 : |K| ^ (1 / κ) ≤ Y := (le_max_right _ _).trans hY
  have h2 := Real.rpow_le_rpow (by positivity) h1 hκ.le
  rw [← Real.rpow_mul (abs_nonneg K), one_div_mul_cancel hκ.ne', Real.rpow_one] at h2
  exact (le_abs_self K).trans h2


/-- the asymptotics for the final hypothesis -/
private theorem p244e_asymp_gen (b₂ c₀ δ : ℝ) (hb₂ : 1 < b₂) (hδ : 0 < δ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      Real.log (b₂ * t) ≤ t / 2 ∧ c₀ + Real.log t ≤ δ * (t - Real.log (b₂ * t)) := by
  obtain ⟨T1, hT1, hT1'⟩ := p244e_log_small (Real.log b₂) (1 / 2) (by norm_num)
  obtain ⟨T2, hT2, hT2'⟩ := p244e_log_small ((c₀ + δ * Real.log b₂) / (1 + δ)) (δ / (1 + δ)) (by positivity)
  refine ⟨max (max T1 T2) 1, le_max_right _ _, ?_⟩
  intro t ht
  have h1 : T1 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have h2 : T2 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hlog : Real.log (b₂ * t) = Real.log b₂ + Real.log t := Real.log_mul (by linarith) ht0.ne'
  have h3 := hT1' t h1
  have h4 := hT2' t h2
  have hKδ : 0 < 1 + δ := by positivity
  refine ⟨?_, ?_⟩
  · rw [hlog]; linarith
  · rw [hlog]
    have h5 : (1 + δ) * (Real.log t + (c₀ + δ * Real.log b₂) / (1 + δ)) ≤
        (1 + δ) * (δ / (1 + δ) * t) := mul_le_mul_of_nonneg_left h4 hKδ.le
    have e1 : (1 + δ) * (Real.log t + (c₀ + δ * Real.log b₂) / (1 + δ)) =
        (1 + δ) * Real.log t + (c₀ + δ * Real.log b₂) := by
      field_simp
    have e2 : (1 + δ) * (δ / (1 + δ) * t) = δ * t := by field_simp
    rw [e1, e2] at h5
    nlinarith

private theorem p244e_h4y (lam y b₁ : ℝ) (hb₁ : 1 < b₁) (hlam0 : 0 < lam) (h4 : 4 ≤ lam ^ (b₁ - 1))
    (hy1 : lam ^ b₁ ≤ y) : 4 * lam ≤ y := by
  have e : lam ^ b₁ = lam * lam ^ (b₁ - 1) := by
    rw [← Real.rpow_one_add' hlam0.le (by linarith)]; ring_nf
  rw [e] at hy1
  nlinarith

private theorem p244e_hfin (δ lam L u t b₂ c₀ : ℝ) (hδ : 0 < δ) (huL : u * L = lam) (hu1 : 1 ≤ u)
    (hL0 : 0 < L) (hL1 : 1 ≤ L) (hLt : L ≤ b₂ * t) (hbt : (b₂ * t) ^ 2 ≤ lam)
    (ht : 0 < t) (hb₂ : 1 < b₂)
    (hc₀ : c₀ = 1 + Real.log 4 + Real.log b₂)
    (h2 : c₀ + Real.log t ≤ δ * (t - Real.log (b₂ * t)))
    (hlogu : t - Real.log (b₂ * t) ≤ Real.log u) :
    L + u * (Real.log 4 + Real.log L) ≤ δ * u * Real.log u := by
  have hu0 : 0 < u := by linarith
  have hLu : L ≤ u := by
    have h1 : L * L ≤ lam := by
      have : L * L ≤ (b₂ * t) ^ 2 := by nlinarith
      linarith
    by_contra hc
    push_neg at hc
    have : u * L < L * L := by nlinarith
    rw [huL] at this; linarith
  have hlogL : Real.log L ≤ Real.log (b₂ * t) := Real.log_le_log hL0 hLt
  have hlog : Real.log (b₂ * t) = Real.log b₂ + Real.log t := Real.log_mul (by linarith) ht.ne'
  have key : 1 + Real.log 4 + Real.log L ≤ δ * Real.log u := by
    have h5 : δ * (t - Real.log (b₂ * t)) ≤ δ * Real.log u := mul_le_mul_of_nonneg_left hlogu hδ.le
    linarith
  have h6 : u * (1 + Real.log 4 + Real.log L) ≤ u * (δ * Real.log u) :=
    mul_le_mul_of_nonneg_left key hu0.le
  nlinarith

private theorem p244e_psmooth_lower_aux (b₁ b₂ δ : ℝ) (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → Real.log x ^ b₁ ≤ y → y ≤ Real.log x ^ b₂ →
      x * Real.exp (-((1 + δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) ≤
        (PsiStar x y : ℝ) := by
  have hb₂1 : 1 < b₂ := by linarith
  obtain ⟨T₀, hT₀1, hT₀⟩ := p244e_asymp_gen b₂ (1 + Real.log 4 + Real.log b₂) δ hb₂1 hδ
  obtain ⟨Y4, hY41, hY4⟩ := p244e_rpow_ge (b₁ - 1) 4 (by linarith)
  refine ⟨Real.exp (max (max 144 Y4) (Real.exp T₀)), ?_⟩
  intro x y hx hy1 hy2
  have hlamge : max (max 144 Y4) (Real.exp T₀) ≤ Real.log x :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).2 hx
  have h144 : 144 ≤ Real.log x := ((le_max_left _ _).trans (le_max_left _ _)).trans hlamge
  have hY4' : Y4 ≤ Real.log x := ((le_max_right _ _).trans (le_max_left _ _)).trans hlamge
  have hexpT : Real.exp T₀ ≤ Real.log x := (le_max_right _ _).trans hlamge
  have hlam0 : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hx)] at this
    linarith
  have hlamE : Real.exp 1 ≤ Real.log x := by linarith [Real.exp_one_lt_d9]
  have ht : T₀ ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hlam0).2 hexpT
  obtain ⟨h1, h2⟩ := hT₀ (Real.log (Real.log x)) ht
  obtain ⟨hy2e, hL1, hL2, hLge⟩ := p244e_L_bounds (Real.log x) b₁ b₂ y hlamE hb₁ hb₂ hy1 hy2
  have hL0 : 0 < Real.log y := by linarith
  have hy0 : 0 < y := by linarith
  have hll1 : (1 : ℝ) ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hlam0]; exact hlamE
  have hll0 : 0 < Real.log (Real.log x) := by linarith
  have hlamy : Real.log x ≤ Real.log x ^ b₁ := by
    calc Real.log x = Real.log x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log x ^ b₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hb₁.le
  have hy144 : 144 ≤ y := by linarith
  have h4y : 4 * Real.log x ≤ y := p244e_h4y _ y b₁ hb₁ hlam0 (hY4 _ hY4') hy1
  have hu_lb : Real.log x / (b₂ * Real.log (Real.log x)) ≤ Real.log x / Real.log y :=
    div_le_div_of_nonneg_left hlam0.le hL0 hL2
  have hb2t : b₂ * Real.log (Real.log x) ≤ Real.exp (Real.log (Real.log x) / 2) := by
    rw [← Real.exp_log (show 0 < b₂ * Real.log (Real.log x) by positivity)]
    exact Real.exp_le_exp.2 h1
  have hb2t2 : (b₂ * Real.log (Real.log x)) ^ 2 ≤ Real.log x := by
    have : (b₂ * Real.log (Real.log x)) ^ 2 ≤ Real.exp (Real.log (Real.log x) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb2t 2
    rw [← Real.exp_nat_mul] at this
    have e : ((2 : ℕ) : ℝ) * (Real.log (Real.log x) / 2) = Real.log (Real.log x) := by push_cast; ring
    rw [e, Real.exp_log hlam0] at this
    exact this
  have hu1 : 1 ≤ Real.log x / Real.log y := by
    have h3 : (1 : ℝ) ≤ Real.log x / (b₂ * Real.log (Real.log x)) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have h5 : 1 ≤ b₂ * Real.log (Real.log x) := by nlinarith
      nlinarith
    exact h3.trans hu_lb
  have hlogu : Real.log (Real.log x) - Real.log (b₂ * Real.log (Real.log x)) ≤
      Real.log (Real.log x / Real.log y) := by
    have h3 : Real.log (Real.log x / (b₂ * Real.log (Real.log x))) ≤ Real.log (Real.log x / Real.log y) :=
      Real.log_le_log (by positivity) hu_lb
    rwa [Real.log_div hlam0.ne' (by positivity)] at h3
  have huL : Real.log x / Real.log y * Real.log y = Real.log x := by field_simp
  have hfin := p244e_hfin δ (Real.log x) (Real.log y) (Real.log x / Real.log y) (Real.log (Real.log x))
    b₂ _ hδ huL hu1 hL0 (by linarith) hL2 hb2t2 hll0 hb₂1 rfl h2 hlogu
  exact p244e_lower_core δ x y hx1 hy144 h4y hu1 hfin

end GP2aLowerHalf

open GP2aLowerHalf

theorem _root_.P2MRelease.sol_GP2aLowerHalf_p244e_psmooth_lower (b₁ b₂ δ : ℝ) (hb₁ : 1 < b₁) (hb₂ : b₁ ≤ b₂) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ x y : ℝ, M ≤ x → Real.log x ^ b₁ ≤ y → y ≤ Real.log x ^ b₂ →
      x * Real.exp (-((1 + δ) * (Real.log x / Real.log y) * Real.log (Real.log x / Real.log y))) ≤
        (PsiStar x y : ℝ) :=
  p244e_psmooth_lower_aux b₁ b₂ δ hb₁ hb₂ hδ
