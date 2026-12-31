/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246p_pairsieve`, Prove2Me theorem bf5a002d-70ed-51dd-bdb9-2d31a35b891d
  https://prove2.me/theorems/bf5a002d-70ed-51dd-bdb9-2d31a35b891d
Submission 5343f239-6914-45c8-a3eb-a97dd090e471 by vincentmele,
  submitted 2026-12-29 18:30 UTC, accepted 2026-12-29 18:32 UTC.
Statement by vincentmele, published 2026-12-29 18:24 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 18:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_pairsieve`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Theorems.Thm_L2MinusVanishing_p245e_fl_upper
import Theorems.Thm_LarsenShiftedCarmichael_p246p_pairrem

/-!
An upper bound of the right order for `#{x ∈ [K₁, K₂) : x ≡ r (mod M), x (h x + a) free of the primes `q < z`,
`q ∤ 2hM`}`: the fundamental lemma of Halberstam–Richert in the form `L2MinusVanishing.p245e_fl_upper`
(sieve dimension `κ = 8`, an upper bound for the true dimension `2`), with the remainder of
`LarsenShiftedCarmichael.p246p_pairrem` and Chebyshev's bound `θ(x) ≤ x log 4` for condition `Ω₂`.
-/

open Finset Real L2MinusVanishing

namespace LarsenShiftedCarmichael.P246pPair

/-- The primes of `[w, u)`. -/
private noncomputable def SP (w u : ℝ) : Finset ℕ :=
  (range ⌈u⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < u)

private theorem lp_nonneg (p : ℕ) : 0 ≤ Real.log p / p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)

private theorem block (w : ℝ) (hw : 1 ≤ w) :
    ∑ p ∈ SP w (2 * w), Real.log p / p ≤ 4 * Real.log 2 := by
  have hθ := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ 2 * w by linarith)
  have hw0 : 0 < w := by linarith
  have h1 : ∑ p ∈ SP w (2 * w), Real.log p / p ≤ ∑ p ∈ SP w (2 * w), Real.log p / w := by
    apply sum_le_sum
    intro p hp
    simp only [SP, mem_filter] at hp
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) hw0 hp.2.2.1
  have h2 : ∑ p ∈ SP w (2 * w), Real.log p ≤ Chebyshev.theta (2 * w) := by
    unfold Chebyshev.theta
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [SP, mem_filter, mem_range] at hp
      simp only [mem_filter, mem_Ioc]
      exact ⟨⟨hp.2.1.pos, Nat.le_floor hp.2.2.2.le⟩, hp.2.1⟩
    · intro p _ _
      exact Real.log_natCast_nonneg p
  rw [← sum_div] at h1
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  calc ∑ p ∈ SP w (2 * w), Real.log p / p ≤ (∑ p ∈ SP w (2 * w), Real.log p) / w := h1
    _ ≤ (Real.log 4 * (2 * w)) / w := div_le_div_of_nonneg_right (h2.trans hθ) hw0.le
    _ = 4 * Real.log 2 := by rw [h3]; field_simp; ring

private theorem sum_union_le (s t : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ s ∪ t, f p ≤ ∑ p ∈ s, f p + ∑ p ∈ t, f p := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ p ∈ s ∩ t, f p := sum_nonneg (fun i _ => hf i)
  linarith

private theorem dyadic (J : ℕ) : ∀ w : ℝ, 1 ≤ w →
    ∑ p ∈ SP w (2 ^ J * w), Real.log p / p ≤ 4 * Real.log 2 * J := by
  induction J with
  | zero =>
    intro w _
    have : SP w (2 ^ 0 * w) = ∅ := by
      apply filter_eq_empty_iff.2
      intro p _ hp
      simp only [pow_zero, one_mul] at hp
      linarith [hp.2.1, hp.2.2]
    rw [this, sum_empty]; simp
  | succ J ih =>
    intro w hw
    have hsub : SP w (2 ^ (J + 1) * w) ⊆ SP w (2 * w) ∪ SP (2 * w) (2 ^ J * (2 * w)) := by
      intro p hp
      simp only [SP, mem_filter, mem_range] at hp
      rw [mem_union]
      by_cases hp2 : (p : ℝ) < 2 * w
      · left
        simp only [SP, mem_filter, mem_range]
        exact ⟨Nat.lt_ceil.2 hp2, hp.2.1, hp.2.2.1, hp2⟩
      · right
        have e : (2 : ℝ) ^ J * (2 * w) = 2 ^ (J + 1) * w := by ring
        simp only [SP, mem_filter, mem_range, e]
        exact ⟨hp.1, hp.2.1, le_of_not_gt hp2, hp.2.2.2⟩
    calc ∑ p ∈ SP w (2 ^ (J + 1) * w), Real.log p / p
        ≤ ∑ p ∈ SP w (2 * w) ∪ SP (2 * w) (2 ^ J * (2 * w)), Real.log p / p :=
          sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => lp_nonneg p)
      _ ≤ ∑ p ∈ SP w (2 * w), Real.log p / p + ∑ p ∈ SP (2 * w) (2 ^ J * (2 * w)), Real.log p / p :=
          sum_union_le _ _ _ lp_nonneg
      _ ≤ 4 * Real.log 2 + 4 * Real.log 2 * J := add_le_add (block w hw) (ih (2 * w) (by linarith))
      _ = 4 * Real.log 2 * ((J + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Mertens' first theorem in the weak form needed for `Ω₂`. -/
private theorem mertens1 (w u : ℝ) (hw : 2 ≤ w) (hwu : w ≤ u) :
    ∑ p ∈ SP w u, Real.log p / p ≤ 4 * Real.log (u / w) + 4 * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw0 : 0 < w := by linarith
  have hq : 1 ≤ u / w := by rw [le_div_iff₀ hw0]; linarith
  have hl0 : 0 ≤ Real.log (u / w) := Real.log_nonneg hq
  set J := ⌈Real.log (u / w) / Real.log 2⌉₊ with hJ
  have hJ1 : Real.log (u / w) / Real.log 2 ≤ J := Nat.le_ceil _
  have hJ2 : (J : ℝ) < Real.log (u / w) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : u ≤ 2 ^ J * w := by
    have h1 : (2 : ℝ) ^ J = Real.exp (J * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h2 : Real.log (u / w) ≤ J * Real.log 2 := by
      rw [div_le_iff₀ hlog2] at hJ1; linarith
    have h3 : u / w ≤ 2 ^ J := by
      rw [h1]
      calc u / w = Real.exp (Real.log (u / w)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (J * Real.log 2) := Real.exp_le_exp.2 h2
    rw [div_le_iff₀ hw0] at h3; linarith
  have hsub : SP w u ⊆ SP w (2 ^ J * w) := by
    intro p hp
    simp only [SP, mem_filter, mem_range] at hp ⊢
    have h4 : (p : ℝ) < 2 ^ J * w := lt_of_lt_of_le hp.2.2.2 hpow
    exact ⟨Nat.lt_ceil.2 h4, hp.2.1, hp.2.2.1, h4⟩
  calc ∑ p ∈ SP w u, Real.log p / p ≤ ∑ p ∈ SP w (2 ^ J * w), Real.log p / p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => lp_nonneg p)
    _ ≤ 4 * Real.log 2 * J := dyadic J w (by linarith)
    _ ≤ 4 * Real.log 2 * (Real.log (u / w) / Real.log 2 + 1) := by
        apply mul_le_mul_of_nonneg_left hJ2.le (by positivity)
    _ = 4 * Real.log (u / w) + 4 * Real.log 2 := by field_simp

/-- `log^s X ≤ (2s)^s X^{1/2}` for `X ≥ 1` and `s > 0`. -/
private theorem log_rpow_le (X s : ℝ) (hX : 1 ≤ X) (hs : 0 < s) :
    Real.log X ^ s ≤ (2 * s) ^ s * X ^ ((1 : ℝ) / 2) := by
  set ε := 1 / (2 * s) with hε
  have hε0 : 0 < ε := by positivity
  have hl := Real.log_le_rpow_div (show 0 ≤ X by linarith) hε0
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX
  calc Real.log X ^ s ≤ (X ^ ε / ε) ^ s := Real.rpow_le_rpow hl0 hl hs.le
    _ = (X ^ ε) ^ s / ε ^ s := Real.div_rpow (by positivity) hε0.le s
    _ = X ^ ((1 : ℝ) / 2) * (2 * s) ^ s := by
        rw [← Real.rpow_mul (by linarith), div_eq_mul_inv]
        congr 1
        · congr 1; rw [hε]; field_simp
        · rw [← Real.inv_rpow hε0.le, hε, one_div, inv_inv]
    _ = (2 * s) ^ s * X ^ ((1 : ℝ) / 2) := by ring

end LarsenShiftedCarmichael.P246pPair

open LarsenShiftedCarmichael.P246pPair

theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246p_pairsieve :
    ∃ B : ℝ, 0 < B ∧ ∀ (h M : ℕ) (a r : ℤ) (K₁ K₂ : ℕ) (z : ℝ),
      0 < h → 0 < M → (a = 1 ∨ a = -1) → K₁ ≤ K₂ →
      3 ≤ ((K₂ : ℝ) - K₁) / M → 2 ≤ z → z ≤ ((K₂ : ℝ) - K₁) / M →
      ({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < z → q ∉ (2 * h * M).primeFactors →
            ¬ (q : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℝ) ≤
        B * (((K₂ : ℝ) - K₁) / M) *
          ∏ q ∈ (Finset.range ⌈z⌉₊).filter
              (fun q : ℕ => q.Prime ∧ (q : ℝ) < z ∧ q ∉ (2 * h * M).primeFactors),
            (1 - 2 / (q : ℝ)) := by
  classical
  obtain ⟨B₀, hB₀⟩ := L2MinusVanishing.p245e_fl_upper 8 (1 / 4) 3 6 2 1 (fun _ => 1)
    (fun U => 2 * (2 * (8 + U)) ^ (8 + U)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
  refine ⟨2 * max B₀ 1, by positivity, ?_⟩
  intro h M a r K₁ K₂ z hh hM ha hK hX3 hz2 hzX
  set X : ℝ := ((K₂ : ℝ) - K₁) / M with hXdef
  set E := (2 * h * M).primeFactors with hE
  have h2E : 2 ∈ E := by
    rw [hE, Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, by rw [mul_assoc]; exact dvd_mul_right _ _, by positivity⟩
  set base := (Finset.Ico K₁ K₂).filter (fun x : ℕ => (x : ℤ) ≡ r [ZMOD M]) with hbase
  set f : ℕ → ℤ := fun x => (x : ℤ) * (h * x + a) with hf
  set A : Multiset ℤ := base.val.map f with hA
  set P : Set ℕ := {q | q ∉ E} with hP
  set ω : ℕ → ℝ := fun q => if q.Prime ∧ q ∉ E then 2 else 0 with hω
  have hX1 : 1 < X := by linarith
  have hX0 : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  -- the sieve conditions
  have hvan : VanishesOff P ω := by
    intro p _ hpP
    simp only [hP, Set.mem_setOf_eq, not_not] at hpP
    simp [hω, hpP]
  have hΩ1 : Omega1 ω 3 := by
    intro p hp
    by_cases hc : p.Prime ∧ p ∉ E
    · have hp2 : p ≠ 2 := fun h2 => hc.2 (h2 ▸ h2E)
      have hp3 : (3 : ℝ) ≤ p := by
        have := hp.two_le
        exact_mod_cast (by omega : 3 ≤ p)
      simp only [hω, if_pos hc]
      constructor
      · positivity
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    · simp only [hω, if_neg hc]
      norm_num
  have hΩ2 : Omega2 ω 8 6 := by
    intro w u hw hwu
    have hm := mertens1 w u hw hwu
    have hlog2 := Real.log_two_lt_d9
    have hle : ∑ p ∈ (Finset.range ⌈u⌉₊).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < u),
        ω p * Real.log p / p ≤ ∑ p ∈ SP w u, 2 * (Real.log p / p) := by
      apply sum_le_sum
      intro p _
      have h1 : ω p ≤ 2 := by simp only [hω]; split_ifs <;> norm_num
      have h0 : 0 ≤ ω p := by simp only [hω]; split_ifs <;> norm_num
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right h1 (lp_nonneg p)
    rw [← mul_sum] at hle
    norm_num at hlog2
    linarith
  -- the remainder
  have hrem : ∀ d : ℕ, Squarefree d → SupportedOn P d →
      |sieveRem A ω X d| ≤ 2 ^ d.primeFactors.card := by
    intro d hd hsupp
    have hdq : ∀ q ∈ d.primeFactors, ¬ q ∣ 2 * h * M := by
      intro q hq hqd
      have := hsupp q hq
      simp only [hP, Set.mem_setOf_eq] at this
      exact this (Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hq, hqd, by positivity⟩)
    have hR := LarsenShiftedCarmichael.p246p_pairrem h M a r K₁ K₂ d hh hM ha hK hd hdq
    have hmult : (multCount A d : ℝ) = (({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧
        (d : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℕ) : ℝ) := by
      congr 1
      unfold multCount
      rw [hA, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [hbase, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq,
        Function.comp, hf]
      tauto
    have homega : omegaSq ω d = 2 ^ d.primeFactors.card := by
      unfold omegaSq
      rw [← Finset.prod_const]
      apply prod_congr rfl
      intro p hp
      have hpE : p ∉ E := hsupp p hp
      simp [hω, Nat.prime_of_mem_primeFactors hp, hpE]
    unfold sieveRem
    rw [hmult, homega]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
    have e : (2 : ℝ) ^ d.primeFactors.card / d * X =
        2 ^ d.primeFactors.card * (((K₂ : ℝ) - K₁) / (M * d)) := by
      rw [hXdef]; field_simp
    rw [e]
    exact hR
  have hR0 : CondR0 A P ω X 1 2 := by
    intro d hd hsupp
    have h1 := hrem d hd hsupp
    have h2 : 0 ≤ X * Real.log X / d := by positivity
    have h3 : (0 : ℝ) ≤ 2 ^ d.primeFactors.card := by positivity
    nlinarith
  have hR1 : ∀ U' : ℝ, 1 ≤ U' → 0 < (fun _ : ℝ => (1 : ℝ)) U' ∧
      CondR1 A P ω X 8 (1 / 4) U' ((fun _ : ℝ => (1 : ℝ)) U')
        ((fun U : ℝ => 2 * (2 * (8 + U)) ^ (8 + U)) U') := by
    intro U' hU'
    refine ⟨one_pos, ?_⟩
    simp only
    unfold CondR1
    set Y := X ^ ((1 : ℝ) / 4) * Real.log X ^ (-(1 : ℝ)) with hY
    have hX4 : 1 ≤ X ^ ((1 : ℝ) / 4) := Real.one_le_rpow hX1.le (by norm_num)
    have hY1 : Y ≤ X ^ ((1 : ℝ) / 4) := by
      rw [hY]
      have : Real.log X ^ (-(1 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlogX (by norm_num)
      have h0 : 0 ≤ X ^ ((1 : ℝ) / 4) := by positivity
      nlinarith
    have hY0 : 0 ≤ Y := by positivity
    have hterm : ∀ d ∈ (Finset.range ⌈Y⌉₊).filter
        (fun d : ℕ => (d : ℝ) < Y ∧ Squarefree d ∧ SupportedOn P d), |sieveRem A ω X d| ≤ Y := by
      intro d hd
      rw [mem_filter] at hd
      have h1 := hrem d hd.2.2.1 hd.2.2.2
      have h2 : (2 : ℝ) ^ d.primeFactors.card ≤ d := by
        have := Finset.pow_card_le_prod d.primeFactors (fun p : ℕ => p) 2
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        rw [Nat.prod_primeFactors_of_squarefree hd.2.2.1] at this
        exact_mod_cast this
      linarith [hd.2.1]
    have hsum := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at hsum
    have hcard : (((Finset.range ⌈Y⌉₊).filter
        (fun d : ℕ => (d : ℝ) < Y ∧ Squarefree d ∧ SupportedOn P d)).card : ℝ) ≤ Y + 1 := by
      have := card_filter_le (Finset.range ⌈Y⌉₊)
        (fun d : ℕ => (d : ℝ) < Y ∧ Squarefree d ∧ SupportedOn P d)
      rw [card_range] at this
      have h2 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY0
      have h3 : (((Finset.range ⌈Y⌉₊).filter
        (fun d : ℕ => (d : ℝ) < Y ∧ Squarefree d ∧ SupportedOn P d)).card : ℝ) ≤ ⌈Y⌉₊ := by
        exact_mod_cast this
      linarith
    have hhalf : X ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) = X ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hsum2 : ∑ d ∈ (Finset.range ⌈Y⌉₊).filter
        (fun d : ℕ => (d : ℝ) < Y ∧ Squarefree d ∧ SupportedOn P d), |sieveRem A ω X d| ≤
        2 * X ^ ((1 : ℝ) / 2) := by
      have h1 : (Y + 1) * Y ≤ 2 * X ^ ((1 : ℝ) / 2) := by nlinarith
      nlinarith
    have hs0 : 0 < 8 + U' := by linarith
    have hlr := log_rpow_le X (8 + U') hX1.le hs0
    have hlpos : 0 < Real.log X ^ (8 + U') := Real.rpow_pos_of_pos (by linarith) _
    rw [le_div_iff₀ hlpos]
    have hXh : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = X := by
      rw [← Real.rpow_add hX0]; norm_num
    have hX2 : 0 ≤ X ^ ((1 : ℝ) / 2) := by positivity
    have hc0 : 0 ≤ (2 * (8 + U')) ^ (8 + U') := by positivity
    calc (∑ d ∈ (Finset.range ⌈Y⌉₊).filter
          (fun d : ℕ => (d : ℝ) < Y ∧ Squarefree d ∧ SupportedOn P d), |sieveRem A ω X d|) *
          Real.log X ^ (8 + U')
        ≤ 2 * X ^ ((1 : ℝ) / 2) * ((2 * (8 + U')) ^ (8 + U') * X ^ ((1 : ℝ) / 2)) := by
          apply mul_le_mul hsum2 hlr hlpos.le (by positivity)
      _ = 2 * (2 * (8 + U')) ^ (8 + U') * (X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)) := by ring
      _ = 2 * (2 * (8 + U')) ^ (8 + U') * X := by rw [hXh]
  -- apply the fundamental lemma
  have key := hB₀ A P ω X 1 hX1 le_rfl hvan hΩ1 hΩ2 hR0 hR1 z hz2 hzX
  -- the sifted count is our count
  have hsift : ((siftedCount A P z : ℕ) : ℝ) = (({x : ℕ | K₁ ≤ x ∧ x < K₂ ∧ (x : ℤ) ≡ r [ZMOD M] ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) < z → q ∉ (2 * h * M).primeFactors →
        ¬ (q : ℤ) ∣ (x : ℤ) * (h * x + a)}.ncard : ℕ) : ℝ) := by
    congr 1
    unfold siftedCount
    rw [hA, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [hbase, Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq,
      Function.comp, hf, hP, hE]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, fun q hq hqz hqE => h4 q hq hqE hqz⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, h3⟩, fun q hq hqE hqz => h4 q hq hqz hqE⟩
  -- the product
  have hW : sieveW ω z = ∏ q ∈ (Finset.range ⌈z⌉₊).filter
      (fun q : ℕ => q.Prime ∧ (q : ℝ) < z ∧ q ∉ (2 * h * M).primeFactors), (1 - 2 / (q : ℝ)) := by
    unfold sieveW
    rw [prod_filter, prod_filter]
    apply prod_congr rfl
    intro q _
    by_cases hq : q.Prime ∧ (q : ℝ) < z
    · by_cases hqE : q ∈ E
      · have : ¬ (q.Prime ∧ (q : ℝ) < z ∧ q ∉ (2 * h * M).primeFactors) := by
          rw [← hE]; tauto
        rw [if_pos hq, if_neg this]
        simp [hω, hqE]
      · have : q.Prime ∧ (q : ℝ) < z ∧ q ∉ (2 * h * M).primeFactors := by
          rw [← hE]; exact ⟨hq.1, hq.2, hqE⟩
        rw [if_pos hq, if_pos this]
        simp [hω, hq.1, hqE]
    · have : ¬ (q.Prime ∧ (q : ℝ) < z ∧ q ∉ (2 * h * M).primeFactors) := by tauto
      rw [if_neg hq, if_neg this]
  have hW0 : 0 ≤ sieveW ω z := by
    unfold sieveW
    apply prod_nonneg
    intro p hp
    rw [mem_filter] at hp
    have h1 := (hΩ1 p hp.2.1).2
    linarith
  rw [← hsift, ← hW]
  have hL : Real.log X ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlogX (by norm_num)
  have hL0 : 0 ≤ Real.log X ^ (-(1 : ℝ)) := by positivity
  have hXW : 0 ≤ X * sieveW ω z := mul_nonneg hX0.le hW0
  have hm : B₀ ≤ max B₀ 1 := le_max_left _ _
  have hm1 : (0 : ℝ) < max B₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  calc ((siftedCount A P z : ℕ) : ℝ) ≤ B₀ * (X * sieveW ω z) * (1 + 1 * Real.log X ^ (-(1 : ℝ))) := key
    _ ≤ max B₀ 1 * (X * sieveW ω z) * (1 + 1 * Real.log X ^ (-(1 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_right hm hXW
    _ ≤ max B₀ 1 * (X * sieveW ω z) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = 2 * max B₀ 1 * X * sieveW ω z := by ring
