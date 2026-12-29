/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.whole_range_count`, Prove2Me theorem f89809cd-9a39-5301-9c94-6c023d0a98fd
  https://prove2.me/theorems/f89809cd-9a39-5301-9c94-6c023d0a98fd
Submission e6378e93-31b4-43da-a9e0-9bf25fc8ab55 by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:47 UTC.
Statement by vincentmele, published 2026-12-25 04:31 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_whole_range_count`;
  4 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_scale_count_wide
open ABCarmichael

/-- Eventually `(log t)^2 ≤ α^2 t^θ`. -/
private lemma p217c_logsq_eventually (α θ : ℝ) (hα : 0 < α) (hθ : 0 < θ) :
    ∀ᶠ t : ℝ in Filter.atTop, (Real.log t) ^ 2 ≤ α ^ 2 * t ^ θ := by
  have h := (isLittleO_log_rpow_atTop (r := θ / 2) (by positivity)).bound hα
  filter_upwards [h, Filter.eventually_gt_atTop 1] with t ht ht1
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht1
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at ht
  calc (Real.log t) ^ 2 ≤ (α * t ^ (θ / 2)) ^ 2 := pow_le_pow_left₀ hlog.le ht 2
    _ = α ^ 2 * t ^ θ := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ (θ / 2)) 2, ← Real.rpow_mul ht0.le]
        congr 2; push_cast; ring

/-- At the scale `z = exp (L / R)`, `R` lies in the range of the count at one scale. Here `L = log X`,
`Λ = log L` and `R Λ / L ∈ [α + ε, 1 - η]`. -/
private lemma p217c_range_ok (α ε η L Λ R : ℝ) (hα : 0 < α) (hε : 0 < ε) (hη : 0 < η)
    (hexpΛ : Real.exp Λ = L) (hΛ1 : 1 ≤ Λ)
    (hsq : Λ ^ 2 ≤ α ^ 2 * L ^ (ε / (α + ε)))
    (hRlo : (α + ε) * L ≤ R * Λ) (hRhi : R * Λ ≤ (1 - η) * L) (hRpos : 0 < R) :
    L ≤ Real.exp (L / R) ∧ R ≤ Real.exp (L / R) ^ (1 - η) ∧
      Real.exp (L / R) ^ α * Real.log (Real.exp (L / R)) ≤ R := by
  have hLpos : 0 < L := hexpΛ ▸ Real.exp_pos _
  have hΛpos : 0 < Λ := by linarith
  have hRL : R ≤ L := by nlinarith
  have hLR : Λ ≤ L / R := by rw [le_div_iff₀ hRpos]; nlinarith
  have hzpos : 0 < Real.exp (L / R) := Real.exp_pos _
  have hlogz : Real.log (Real.exp (L / R)) = L / R := Real.log_exp _
  refine ⟨?_, ?_, ?_⟩
  · calc L = Real.exp Λ := hexpΛ.symm
      _ ≤ Real.exp (L / R) := Real.exp_le_exp.2 hLR
  · rw [Real.rpow_def_of_pos hzpos, hlogz]
    have h1 : Λ ≤ L / R * (1 - η) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]; nlinarith
    calc R ≤ L := hRL
      _ = Real.exp Λ := hexpΛ.symm
      _ ≤ _ := Real.exp_le_exp.2 h1
  · have hLR2 : L / R ≤ Λ / (α + ε) := by
      rw [div_le_div_iff₀ hRpos (by positivity)]; nlinarith
    have hA0 : 0 < L ^ (α / (α + ε)) := Real.rpow_pos_of_pos hLpos _
    have h1 : Real.exp (L / R) ^ α ≤ L ^ (α / (α + ε)) := by
      rw [Real.rpow_def_of_pos hzpos, Real.rpow_def_of_pos hLpos, hlogz]
      apply Real.exp_le_exp.2
      have hlogL : Real.log L = Λ := by rw [← hexpΛ, Real.log_exp]
      rw [hlogL]
      calc L / R * α ≤ Λ / (α + ε) * α := mul_le_mul_of_nonneg_right hLR2 hα.le
        _ = Λ * (α / (α + ε)) := by ring
    have h2 : Real.log (Real.exp (L / R)) ≤ Λ / α := by
      rw [hlogz]
      calc L / R ≤ Λ / (α + ε) := hLR2
        _ ≤ Λ / α := div_le_div_of_nonneg_left hΛpos.le hα (by linarith)
    have hlz0 : 0 ≤ Real.log (Real.exp (L / R)) := by rw [hlogz]; positivity
    have hAB : L ^ (α / (α + ε)) * L ^ (ε / (α + ε)) = L := by
      rw [← Real.rpow_add hLpos]
      have : α / (α + ε) + ε / (α + ε) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have h3 : L ^ (α / (α + ε)) * (Λ / α) ≤ α * L / Λ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hα hΛpos]
      have := mul_le_mul_of_nonneg_left hsq hA0.le
      nlinarith [hAB]
    have h4 : α * L / Λ ≤ R := by
      rw [div_le_iff₀ hΛpos]; nlinarith
    calc Real.exp (L / R) ^ α * Real.log (Real.exp (L / R))
        ≤ L ^ (α / (α + ε)) * (Λ / α) := mul_le_mul h1 h2 hlz0 hA0.le
      _ ≤ α * L / Λ := h3
      _ ≤ R := h4

/-- The exponent: `(1 - ε) R log (z / R) ≥ L (1 - R Λ / L - ε)` for `z = exp (L / R)`, `Λ = log L`. -/
private lemma p217c_range_exponent (ε L Λ R : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hLpos : 0 < L)
    (hΛ : Λ = Real.log L) (hΛ0 : 0 ≤ Λ) (hRpos : 0 < R) (hRL : R ≤ L) :
    L * (1 - R * Λ / L - ε) ≤ (1 - ε) * R * Real.log (Real.exp (L / R) / R) := by
  have hlogR : Real.log R ≤ Λ := by rw [hΛ]; exact Real.log_le_log hRpos hRL
  have hlogdiv : Real.log (Real.exp (L / R) / R) = L / R - Real.log R := by
    rw [Real.log_div (Real.exp_pos _).ne' hRpos.ne', Real.log_exp]
  have e1 : L * (1 - R * Λ / L - ε) = L - R * Λ - ε * L := by field_simp
  have e2 : (1 - ε) * R * Real.log (Real.exp (L / R) / R) = (1 - ε) * (L - R * Real.log R) := by
    rw [hlogdiv]; field_simp
  rw [e1, e2]
  have hQ : L - R * Λ ≤ L - R * Real.log R := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ 1 - ε)
  nlinarith [mul_nonneg hε.le (mul_nonneg hRpos.le hΛ0)]

/-- The count at scale `z` lies below the count at height `X = z ^ R`. -/
private lemma p217c_range_count (c : ℕ) (a u v : ℤ) (M₀ : ℕ) (X z : ℝ) (R : ℕ) (hX0 : 0 < X)
    (hzR : z ^ R = X) :
    ((ABCarmichaelOmega.exactOmegaSet c a u v M₀ z R).ncard : ℝ) ≤
      ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ X ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  have hsub : ABCarmichaelOmega.exactOmegaSet c a u v M₀ z R ⊆
      {n : ℕ | Squarefree n ∧ (n : ℝ) ≤ X ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u} := by
    intro n hn
    obtain ⟨hsq, hcard, hp⟩ := hn
    refine ⟨hsq, ?_, hcard, fun p hp' => ⟨(hp p hp').2.2.1, (hp p hp').2.2.2⟩⟩
    have hn_eq : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    calc (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := hn_eq
      _ ≤ ∏ p ∈ n.primeFactors, z :=
          Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _) (fun p hp' => (hp p hp').2.1)
      _ = z ^ R := by rw [Finset.prod_const, hcard]
      _ = X := hzR
  have hfin : {n : ℕ | Squarefree n ∧ (n : ℝ) ≤ X ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.Finite := by
    apply Set.Finite.subset (Finset.range (⌊X⌋₊ + 1)).finite_toSet
    intro n hn
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le ((Nat.le_floor_iff hX0.le).2 hn.2.1)
  exact_mod_cast Set.ncard_le_ncard hsub hfin

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_whole_range_count (hGRH : GRHStatement) (c : ℕ) (hc : 1 ≤ c) (a u v : ℤ)
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (M₀ : ℕ) (hM₀ : 1 ≤ M₀)
    (hM₀uv : Nat.Coprime M₀ (u * v).natAbs)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply c a (u * v).natAbs α)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) (hαεη : α + ε ≤ 1 - η) :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∀ R : ℕ,
      (α + ε) * (Real.log X / Real.log (Real.log X)) ≤ R →
      (R : ℝ) ≤ (1 - η) * (Real.log X / Real.log (Real.log X)) →
      X ^ (1 - (R : ℝ) * Real.log (Real.log X) / Real.log X - ε) ≤
        ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ X ∧ n.primeFactors.card = R ∧
          ∀ p ∈ n.primeFactors, Int.gcd ((c : ℤ) * p - a) (u * v) = 1 ∧
            ((Nat.lcm M₀ ((c : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ v * n - u}.ncard : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := ABCarmichaelOmega.scale_count_wide hGRH c hc a u v ha hu hv M₀ hM₀ hM₀uv α hα₀
    hα₁ hS ε hε η hη
  have hθ : 0 < ε / (α + ε) := by positivity
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (p217c_logsq_eventually α (ε / (α + ε)) hα₀ hθ)
  refine ⟨Real.exp (max (max x₀ T) (Real.exp 1)), fun X hX R hR1 hR2 => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  set L := Real.log X with hLdef
  set Λ := Real.log L with hΛdef
  have hLM : max (max x₀ T) (Real.exp 1) ≤ L := (Real.le_log_iff_exp_le hX0).2 hX
  have hLx₀ : x₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLM
  have hLT : T ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLM
  have hLe : Real.exp 1 ≤ L := le_trans (le_max_right _ _) hLM
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hΛ1 : 1 ≤ Λ := (Real.le_log_iff_exp_le hLpos).2 hLe
  have hΛpos : 0 < Λ := by linarith
  have hε1 : ε < 1 := by linarith
  have hexpΛ : Real.exp Λ = L := Real.exp_log hLpos
  have hRlo : (α + ε) * L ≤ R * Λ := by
    have := hR1; rw [← mul_div_assoc, div_le_iff₀ hΛpos] at this; exact this
  have hRhi : (R : ℝ) * Λ ≤ (1 - η) * L := by
    have := hR2; rw [← mul_div_assoc, le_div_iff₀ hΛpos] at this; linarith
  have hRpos : (0 : ℝ) < R := by
    by_contra h
    have : (R : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg R)
    rw [this] at hRlo
    nlinarith
  have hRL : (R : ℝ) ≤ L := by nlinarith
  obtain ⟨hzL, hup, hlow⟩ := p217c_range_ok α ε η L Λ R hα₀ hε hη hexpΛ hΛ1 (hT L hLT) hRlo hRhi hRpos
  have hcount := hx₀ (Real.exp (L / R)) (hLx₀.trans hzL) R hlow hup
  have hzR : Real.exp (L / R) ^ R = X := by
    rw [← Real.exp_nat_mul]
    have : (R : ℝ) * (L / R) = L := by field_simp
    rw [this, hLdef, Real.exp_log hX0]
  refine le_trans ?_ (le_trans hcount (p217c_range_count c a u v M₀ X _ R hX0 hzR))
  rw [Real.rpow_def_of_pos hX0]
  exact Real.exp_le_exp.2 (p217c_range_exponent ε L Λ R hε hε1 hLpos hΛdef hΛpos.le hRpos hRL)
