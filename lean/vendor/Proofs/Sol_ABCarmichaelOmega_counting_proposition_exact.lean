/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.counting_proposition_exact`, Prove2Me theorem a6ea7f35-feaf-5085-b7fc-b4fed1a4dffd
  https://prove2.me/theorems/a6ea7f35-feaf-5085-b7fc-b4fed1a4dffd
Submission 8daed520-252d-4dec-b78b-835b57d42e61 by vincentmele,
  submitted 2026-12-25 01:09 UTC, accepted 2026-12-25 01:11 UTC.
Statement by vincentmele, published 2026-12-25 00:27 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 01:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_counting_proposition_exact`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_scale_count
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212f_log_le (δ : ℝ) (hδ : 0 < δ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → Real.log L ≤ δ * L := by
  have h := Real.isLittleO_log_id_atTop.def hδ
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL => ?_⟩
  have h1 := hL₀ L (le_trans (le_max_left _ _) hL)
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1), abs_of_nonneg (by linarith : 0 ≤ L)] using h1

/-- The inequalities on the scale `x = exp ((L - 2 log L)/α)`, for `L = log R` large. -/
private lemma p212f_key (α ε K : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2) (hε : 0 < ε) (ε' : ℝ) (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1 / 2)
    (hε'2 : ε' ≤ α * ε / 2) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      1 / α ≤ L ∧ K ≤ (L - 2 * Real.log L) / α ∧ L ≤ (1 - α) * ((L - 2 * Real.log L) / α) ∧
      (1 / α - 1 - ε) * L ≤ (1 - ε') * ((L - 2 * Real.log L) / α - L) := by
  obtain ⟨A, hA1, hA⟩ := p212f_log_le (1 / 4) (by norm_num)
  obtain ⟨B, hB1, hB⟩ := p212f_log_le ((1 - 2 * α) / (2 * (1 - α))) (by
    apply div_pos <;> linarith)
  obtain ⟨C, hC1, hC⟩ := p212f_log_le (α * ε / 4) (by positivity)
  refine ⟨max (max A B) (max (max C (1 / α)) (2 * α * |K|)), le_trans hA1 (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) le_rfl)), fun L hL => ?_⟩
  have hLA : A ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLB : B ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLC : C ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hLα : 1 / α ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hLK : 2 * α * |K| ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := le_trans hA1 hLA
  have hLpos : 0 < L := by linarith
  have hlogA := hA L hLA
  have hlogB := hB L hLB
  have hlogC := hC L hLC
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h1α : 1 / α * α = 1 := by field_simp
  refine ⟨hLα, ?_, ?_, ?_⟩
  · -- K ≤ (L - 2 log L)/α
    rw [le_div_iff₀ h0]
    have : α * K ≤ α * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) h0.le
    nlinarith
  · -- L ≤ (1-α) * ((L - 2 log L)/α)
    have hγ : (1 - α) * ((L - 2 * Real.log L) / α) = (1 - α) / α * (L - 2 * Real.log L) := by ring
    rw [hγ, ← sub_nonneg]
    have h1a : 0 < 1 - α := by linarith
    have hlogB' : Real.log L * (2 * (1 - α)) ≤ (1 - 2 * α) * L := by
      have hB' := hlogB
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hB'
      exact hB'
    have hkey : (1 - α) / α * (L - 2 * Real.log L) - L = ((1 - α) * (L - 2 * Real.log L) - α * L) / α := by
      field_simp
    rw [hkey]
    apply div_nonneg ?_ h0.le
    nlinarith
  · -- the lower bound
    have hc : (1 / α - 1 - ε / 2) * L ≤ (L - 2 * Real.log L) / α - L := by
      have e : (L - 2 * Real.log L) / α - L = (1 / α - 1) * L - 2 / α * Real.log L := by ring
      rw [e]
      have : 2 / α * Real.log L ≤ ε / 2 * L := by
        have h2 : Real.log L ≤ α * ε / 4 * L := hlogC
        calc 2 / α * Real.log L ≤ 2 / α * (α * ε / 4 * L) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ε / 2 * L := by field_simp; ring
      nlinarith
    have hcL : (1 - ε') * ((1 / α - 1 - ε / 2) * L) ≤ (1 - ε') * ((L - 2 * Real.log L) / α - L) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    refine le_trans ?_ hcL
    have hε'c : ε' * (1 / α - 1 - ε / 2) ≤ ε / 2 := by
      rcases le_or_gt (1 / α - 1 - ε / 2) 0 with h | h
      · have : ε' * (1 / α - 1 - ε / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε'0 h
        linarith
      · have h3 : ε' * (1 / α - 1 - ε / 2) ≤ ε' * (1 / α) :=
          mul_le_mul_of_nonneg_left (by linarith) hε'0
        have h4 : ε' * (1 / α) ≤ ε / 2 := by
          rw [mul_one_div, div_le_iff₀ h0]
          linarith
        linarith
    have hfin : 1 / α - 1 - ε ≤ (1 - ε') * (1 / α - 1 - ε / 2) := by nlinarith
    have := mul_le_mul_of_nonneg_right hfin hLpos.le
    nlinarith

/-- The members of `exactOmegaSet` at scale `x` are counted by the set of the statement, when `√x > B₀`, `x ≥ 1`
and `x ^ R ≤ T`. -/
private lemma p212f_subset (c : ℕ) (a u v : ℤ) (M₀ B₀ R : ℕ) (x T : ℝ) (hB : (B₀ : ℝ) < Real.sqrt x)
    (_hx1 : 1 ≤ x) (hxT : x ^ R ≤ T) :
    exactOmegaSet c a u v M₀ x R ⊆
      {n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, (B₀ : ℝ) < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u} := by
  rintro n ⟨hsq, hcard, hall⟩
  refine ⟨hsq, ?_, hcard, fun p hp => ?_⟩
  · have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have h2 : ∏ p ∈ n.primeFactors, (p : ℝ) ≤ ∏ _p ∈ n.primeFactors, x :=
      Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hp => (hall p hp).2.1)
    rw [Finset.prod_const, hcard] at h2
    linarith
  · obtain ⟨h1, _, h3, h4⟩ := hall p hp
    exact ⟨hB.trans h1, h3, h4⟩

private lemma p212f_finite (T : ℝ) (S : Set ℕ) (hS : ∀ n ∈ S, (n : ℝ) ≤ T) : S.Finite := by
  refine (Set.finite_Iic ⌈T⌉₊).subset fun n hn => ?_
  exact (Nat.cast_le (α := ℝ)).mp ((hS n hn).trans (Nat.le_ceil T))

/-- The real-analytic part: the scale `x = exp ((L - 2 log L)/α)`, `L = log R`. -/
private lemma p212f_scale (α ε ε' x₀ K L₀ : ℝ) (B₀ R : ℕ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hR1 : 1 ≤ R)
    (hK1 : Real.log (max x₀ 1) ≤ K) (hK2 : 2 * Real.log ((B₀ : ℝ) + 1) ≤ K) (hL₀1 : 1 ≤ L₀)
    (hL₀ : ∀ L : ℝ, L₀ ≤ L →
      1 / α ≤ L ∧ K ≤ (L - 2 * Real.log L) / α ∧ L ≤ (1 - α) * ((L - 2 * Real.log L) / α) ∧
      (1 / α - 1 - ε) * L ≤ (1 - ε') * ((L - 2 * Real.log L) / α - L))
    (hLL : L₀ ≤ Real.log R) :
    ∃ x : ℝ, x₀ ≤ x ∧ 1 ≤ x ∧ (B₀ : ℝ) < Real.sqrt x ∧ x ^ α * Real.log x ≤ R ∧
      (R : ℝ) ≤ x ^ (1 - α) ∧
      (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ Real.exp ((1 - ε') * R * Real.log (x / R)) ∧
      x ^ R ≤ (R : ℝ) ^ ((R : ℝ) / α) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  set L : ℝ := Real.log R with hLdef
  obtain ⟨hLα, hLK, hLD, hLE⟩ := hL₀ L hLL
  have hL1 : 1 ≤ L := le_trans hL₀1 hLL
  have hLpos : 0 < L := by linarith only [hL1]
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hRexp : Real.exp L = R := Real.exp_log hRpos
  set t : ℝ := (L - 2 * Real.log L) / α with ht
  set x : ℝ := Real.exp t with hxdef
  have hxpos : 0 < x := Real.exp_pos t
  have hlogx : Real.log x = t := Real.log_exp t
  have htK1 : Real.log (max x₀ 1) ≤ t := le_trans hK1 hLK
  have htK2 : 2 * Real.log ((B₀ : ℝ) + 1) ≤ t := le_trans hK2 hLK
  have hmaxpos : 0 < max x₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmax : max x₀ 1 ≤ x := (Real.log_le_iff_le_exp hmaxpos).mp htK1
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hmax
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hmax
  have hB₀pos : (0 : ℝ) < (B₀ : ℝ) + 1 := by positivity
  have hBx : ((B₀ : ℝ) + 1) ^ 2 ≤ x := by
    have h1 : ((B₀ : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log ((B₀ : ℝ) + 1)) := by
      rw [show 2 * Real.log ((B₀ : ℝ) + 1) = Real.log ((B₀ : ℝ) + 1) + Real.log ((B₀ : ℝ) + 1) by ring,
        Real.exp_add, Real.exp_log hB₀pos]
      ring
    rw [h1]
    exact Real.exp_le_exp.mpr htK2
  have hBsqrt : (B₀ : ℝ) < Real.sqrt x := by
    rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    refine lt_of_lt_of_le ?_ hBx
    nlinarith only [(Nat.cast_nonneg B₀ : (0 : ℝ) ≤ B₀)]
  have hxα : x ^ α = R / L ^ 2 := by
    have htα : t * α = L - 2 * Real.log L := by rw [ht]; exact div_mul_cancel₀ _ hα₀.ne'
    rw [hxdef, ← Real.exp_mul, htα, Real.exp_sub, hRexp]
    congr 1
    rw [show 2 * Real.log L = Real.log L + Real.log L by ring, Real.exp_add, Real.exp_log hLpos]
    ring
  have htL : t ≤ L / α := by
    rw [ht]
    exact div_le_div_of_nonneg_right (by linarith only [hlog0]) hα₀.le
  have hC : x ^ α * Real.log x ≤ R := by
    rw [hxα, hlogx]
    have h1 : t ≤ L ^ 2 := by
      have h2 : L / α ≤ L * L :=
        calc L / α = L * (1 / α) := by ring
          _ ≤ L * L := mul_le_mul_of_nonneg_left hLα hLpos.le
      calc t ≤ L / α := htL
        _ ≤ L * L := h2
        _ = L ^ 2 := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hLpos 2)]
    exact mul_le_mul_of_nonneg_left h1 hRpos.le
  have hD : (R : ℝ) ≤ x ^ (1 - α) := by
    rw [hxdef, ← Real.exp_mul, ← hRexp]
    exact Real.exp_le_exp.mpr (by linarith only [hLD])
  have hlogxR : Real.log (x / R) = t - L := by
    rw [Real.log_div hxpos.ne' hRpos.ne', hlogx]
  have hpow : (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ Real.exp ((1 - ε') * R * Real.log (x / R)) := by
    rw [Real.rpow_def_of_pos hRpos, hlogxR]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hLE hRpos.le
    have e1 : L * ((1 / α - 1 - ε) * R) = R * ((1 / α - 1 - ε) * L) := by ring
    have e2 : (1 - ε') * R * (t - L) = R * ((1 - ε') * (t - L)) := by ring
    rw [e1, e2]
    exact h1
  have hxT : x ^ R ≤ (R : ℝ) ^ ((R : ℝ) / α) := by
    rw [hxdef, ← Real.exp_nat_mul, Real.rpow_def_of_pos hRpos]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left htL hRpos.le
    have e : (R : ℝ) * (L / α) = L * ((R : ℝ) / α) := by ring
    linarith only [h1, e]
  exact ⟨x, hx0, hx1, hBsqrt, hC, hD, hpow, hxT⟩

private theorem p212f_main (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℕ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
        ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ (R : ℝ) ^ ((R : ℝ) / α) ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, (B₀ : ℝ) < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  have hε'0 : 0 < min (1 / 2) (α * ε / 2) := lt_min (by norm_num) (by positivity)
  obtain ⟨x₀, hx₀⟩ := scale_count hGRH c hc a u v ha hu hv M₀ hM₀ hM₀uv α hα₀ hα₁ hS
    (min (1 / 2) (α * ε / 2)) hε'0
  obtain ⟨L₀, hL₀1, hL₀⟩ := p212f_key α ε
    (max (Real.log (max x₀ 1)) (2 * Real.log ((B₀ : ℝ) + 1))) hα₀ hα₁ hε
    (min (1 / 2) (α * ε / 2)) hε'0.le (min_le_left _ _) (min_le_right _ _)
  refine ⟨max 1 ⌈Real.exp L₀⌉₊, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRe : Real.exp L₀ ≤ (R : ℝ) := by
    have := le_trans (le_max_right _ _) hR
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hLL : L₀ ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).mpr hRe
  obtain ⟨x, hx0, hx1, hBsqrt, hC, hD, hpow, hxT⟩ := p212f_scale α ε (min (1 / 2) (α * ε / 2)) x₀ _ L₀ B₀ R
    hα₀ hα₁ hR1 (le_max_left _ _) (le_max_right _ _) hL₀1 hL₀ hLL
  have hsc := hx₀ x hx0 R hC hD
  refine hpow.trans (hsc.trans ?_)
  have hsub := p212f_subset c a u v M₀ B₀ R x _ hBsqrt hx1 hxT
  have hfin : ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ (R : ℝ) ^ ((R : ℝ) / α) ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, (B₀ : ℝ) < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u} : Set ℕ).Finite :=
    p212f_finite _ _ (fun n hn => hn.2.1)
  exact_mod_cast Set.ncard_le_ncard hsub hfin

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_counting_proposition_exact (hGRH : ABCarmichael.GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs) (B₀ : ℕ) (hB₀ : 1 ≤ B₀)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : ABCarmichael.Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
        ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ (R : ℝ) ^ ((R : ℝ) / α) ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, (B₀ : ℝ) < p ∧ Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) :=
  ABCarmichaelOmega.p212f_main hGRH c hc a u v ha hu hv M₀ hM₀ hM₀uv B₀ hB₀ α hα₀ hα₁ hS ε hε
