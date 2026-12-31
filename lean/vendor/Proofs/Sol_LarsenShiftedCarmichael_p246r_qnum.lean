/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246r_qnum`, Prove2Me theorem 6396f3db-dfd9-5de7-b778-8da03537fe0d
  https://prove2.me/theorems/6396f3db-dfd9-5de7-b778-8da03537fe0d
Submission b56f81bd-6370-43ea-ba33-e4799f254232 by vincentmele,
  submitted 2026-12-30 01:05 UTC, accepted 2026-12-30 01:07 UTC.
Statement by vincentmele, published 2026-12-30 00:52 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 01:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_qnum`;
  0 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael

/-!
# The thinning probability of the moduli and its bounds

With `π(p) = y^θ/p`, `S₀ = Σ_{q ∈ Q₀} ∏_{p | (q-1)/2} π(p)` and `T₀ = y^{θ+ρ}/(20 log^κ y)`, the probability
`π₃ = T₀/S₀` lies in `[0, 1]`, and `S₀ ≥ 2C (y^θ)^ℓ/log³ y` gives the bounds for `π₃ (y^θ)^{ℓ-1}` and `π₃`; the
products `∏ π = (y^θ)^ℓ/m_q` lie in `[2(y^θ)^ℓ/y, 3 log⁴ y (y^θ)^ℓ/y]`, which compares the weight of any `F ⊆ Q₀`
with `|F|`.
-/

namespace LarsenShiftedCarmichael

open Finset

end LarsenShiftedCarmichael

open LarsenShiftedCarmichael Finset

set_option maxHeartbeats 1600000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246r_qnum (ι ρ C y : ℝ) (κ : ℕ) (hι : 0 < ι) (hι' : ι ≤ 1 / 100) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 18 - 3 * ι) (hC : 0 < C) (hy1 : 1 ≤ y) (hL : 2 ≤ Real.log y)
    (H2 : y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 ≤ 40 * C * Real.log y ^ κ)
    (ℓ : ℕ) (hℓ2 : 2 ≤ ℓ) (hℓ6 : ℓ ≤ 6) (Q₀ : Finset ℕ)
    (hQ₀ : ∀ q ∈ Q₀, q.Prime ∧ y / Real.log y ^ 4 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ Odd ((q - 1) / 2) ∧
      Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card = ℓ ∧
      ∀ p ∈ ((q - 1) / 2).primeFactors, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ))
    (hcard : C * y / Real.log y ^ 3 ≤ (Q₀.card : ℝ)) :
    ∃ π₃ : ℝ, 0 ≤ π₃ ∧ π₃ ≤ 1 ∧
      π₃ * ∑ q ∈ Q₀, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) =
        y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) ∧
      π₃ * (y ^ (1 / 6 - 2 * ι)) ^ (ℓ - 1) ≤ y ^ ρ * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ∧
      π₃ ≤ y ^ (ρ - (1 / 6 - 2 * ι)) * Real.log y ^ 3 / (40 * C * Real.log y ^ κ) ∧
      ∀ F ⊆ Q₀, 0 ≤ π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) ∧
        π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ) ≤
          y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ) ∧
        2 * (F.card : ℝ) * (y ^ (1 / 6 - 2 * ι + ρ) / (20 * Real.log y ^ κ)) ≤
          3 * Real.log y ^ 4 * Q₀.card *
            (π₃ * ∑ q ∈ F, ∏ a ∈ ((q - 1) / 2).primeFactors, y ^ (1 / 6 - 2 * ι) / (a : ℝ)) := by
  classical
  -- notation and basic facts
  set L := Real.log y with hLdef
  set θ : ℝ := 1 / 6 - 2 * ι with hθ
  have hy0 : 0 < y := by linarith
  have hL0 : 0 < L := by linarith
  have hyθ1 : 1 ≤ y ^ θ := Real.one_le_rpow hy1 (by rw [hθ]; linarith)
  have hyρ1 : 1 ≤ y ^ ρ := Real.one_le_rpow hy1 hρ.le
  have hρθ : ρ < θ := by rw [hθ]; linarith
  set A : ℕ → Finset ℕ := fun q => ((q - 1) / 2).primeFactors with hA
  set U := Q₀.biUnion A with hU
  set π : ℕ → ℝ := fun p => y ^ θ / p with hπ
  have hQodd : ∀ q ∈ Q₀, Odd q ∧ 3 ≤ q := by
    intro q hq
    obtain ⟨hqp, -, -, hodd, -⟩ := hQ₀ q hq
    have h2 : q ≠ 2 := by rintro rfl; simp at hodd
    have hqo : Odd q := hqp.odd_of_ne_two h2
    refine ⟨hqo, ?_⟩
    obtain ⟨j, hj⟩ := hodd
    omega
  have hharm : ∀ q ∈ Q₀, Odd q ∧ 3 ≤ q ∧ (q : ℝ) ≤ y ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card = ℓ := fun q hq =>
    ⟨(hQodd q hq).1, (hQodd q hq).2, (hQ₀ q hq).2.2.1, (hQ₀ q hq).2.2.2.2.1, (hQ₀ q hq).2.2.2.2.2.1⟩
  -- the primes of U are large, so π ≤ 1
  have hUbig : ∀ p ∈ U, y ^ ((1 : ℝ) / 6 - ι) ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.1 hp
    exact (hQ₀ q hq).2.2.2.2.2.2 p hpq
  have hθle : y ^ θ ≤ y ^ ((1 : ℝ) / 6 - ι) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by rw [hθ]; linarith)
  have hπU : ∀ p ∈ U, 0 ≤ π p ∧ π p ≤ 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) (hUbig p hp)
    refine ⟨div_nonneg (by positivity) hp0.le, ?_⟩
    rw [hπ, div_le_one hp0]; exact le_trans hθle (hUbig p hp)
  -- ∏_{A q} π = (y^θ)^ℓ / m_q and its bounds
  have hprodA : ∀ q ∈ Q₀, ∏ a ∈ A q, π a = (y ^ θ) ^ ℓ / (((q - 1) / 2 : ℕ) : ℝ) := by
    intro q hq
    simp only [hA, hπ]
    rw [Finset.prod_div_distrib, Finset.prod_const, (hQ₀ q hq).2.2.2.2.2.1, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (hQ₀ q hq).2.2.2.2.1]
  have hmq_up : ∀ q ∈ Q₀, (((q - 1) / 2 : ℕ) : ℝ) ≤ y / 2 := by
    intro q hq
    have h1 : 2 * ((q - 1) / 2) ≤ q := by omega
    have h2 : ((2 * ((q - 1) / 2) : ℕ) : ℝ) ≤ q := by exact_mod_cast h1
    push_cast at h2
    linarith [(hQ₀ q hq).2.2.1]
  have hmq_low : ∀ q ∈ Q₀, y / (3 * L ^ 4) ≤ (((q - 1) / 2 : ℕ) : ℝ) := by
    intro q hq
    have h3 := (hQodd q hq).2
    have h1 : q ≤ 3 * ((q - 1) / 2) := by obtain ⟨j, hj⟩ := (hQodd q hq).1; omega
    have h2 : (q : ℝ) ≤ 3 * (((q - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 := (hQ₀ q hq).2.1
    have e : y / (3 * L ^ 4) = (y / L ^ 4) / 3 := by ring
    rw [e]
    linarith
  have hmq_pos : ∀ q ∈ Q₀, (0 : ℝ) < (((q - 1) / 2 : ℕ) : ℝ) :=
    fun q hq => lt_of_lt_of_le (by positivity) (hmq_low q hq)
  have hprod_low : ∀ q ∈ Q₀, 2 * (y ^ θ) ^ ℓ / y ≤ ∏ a ∈ A q, π a := by
    intro q hq
    rw [hprodA q hq]
    have hX : 0 ≤ (y ^ θ) ^ ℓ := pow_nonneg (by linarith) ℓ
    calc 2 * (y ^ θ) ^ ℓ / y = (y ^ θ) ^ ℓ / (y / 2) := by field_simp
      _ ≤ (y ^ θ) ^ ℓ / (((q - 1) / 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hX (hmq_pos q hq) (hmq_up q hq)
  have hprod_up : ∀ q ∈ Q₀, ∏ a ∈ A q, π a ≤ 3 * L ^ 4 * (y ^ θ) ^ ℓ / y := by
    intro q hq
    rw [hprodA q hq]
    have hX : 0 ≤ (y ^ θ) ^ ℓ := pow_nonneg (by linarith) ℓ
    calc (y ^ θ) ^ ℓ / (((q - 1) / 2 : ℕ) : ℝ) ≤ (y ^ θ) ^ ℓ / (y / (3 * L ^ 4)) :=
          div_le_div_of_nonneg_left hX (by positivity) (hmq_low q hq)
      _ = 3 * L ^ 4 * (y ^ θ) ^ ℓ / y := by field_simp
  -- S₀, T₀, π₃
  set N := Q₀.card with hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hcard
  set S₀ := ∑ q ∈ Q₀, ∏ a ∈ A q, π a with hS₀
  have hS₀low : (N : ℝ) * (2 * (y ^ θ) ^ ℓ / y) ≤ S₀ := by
    rw [hS₀, hN, ← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hprod_low
  have hS₀pos : 0 < S₀ := lt_of_lt_of_le (by positivity) hS₀low
  set T₀ : ℝ := y ^ (θ + ρ) / (20 * L ^ κ) with hT₀
  have hT₀pos : 0 < T₀ := by positivity
  set π₃ : ℝ := T₀ / S₀ with hπ₃
  have hπ₃0 : 0 ≤ π₃ := div_nonneg hT₀pos.le hS₀pos.le
  have hT₀eq : π₃ * S₀ = T₀ := by rw [hπ₃]; field_simp
  have hyθρ : y ^ (θ + ρ) = y ^ θ * y ^ ρ := Real.rpow_add hy0 θ ρ
  -- π₃ (y^θ)^ℓ ≤ y^{θ+ρ} L³/(40 C L^κ)
  have hkey : π₃ * (y ^ θ) ^ ℓ ≤ y ^ θ * y ^ ρ * L ^ 3 / (40 * C * L ^ κ) := by
    have h1 : 2 * C * (y ^ θ) ^ ℓ / L ^ 3 ≤ S₀ := by
      refine le_trans ?_ hS₀low
      rw [div_le_iff₀ (by positivity)]
      have := hcard
      rw [div_le_iff₀ (by positivity)] at this
      have hyl : 0 ≤ (y ^ θ) ^ ℓ := pow_nonneg (by linarith) ℓ
      calc 2 * C * (y ^ θ) ^ ℓ = 2 * (y ^ θ) ^ ℓ / y * (C * y) := by field_simp
        _ ≤ 2 * (y ^ θ) ^ ℓ / y * (↑N * L ^ 3) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ↑N * (2 * (y ^ θ) ^ ℓ / y) * L ^ 3 := by ring
    have hpos : 0 < 2 * C * (y ^ θ) ^ ℓ / L ^ 3 := by positivity
    calc π₃ * (y ^ θ) ^ ℓ = T₀ / S₀ * (y ^ θ) ^ ℓ := rfl
      _ ≤ T₀ / (2 * C * (y ^ θ) ^ ℓ / L ^ 3) * (y ^ θ) ^ ℓ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_left hT₀pos.le hpos h1
      _ = y ^ θ * y ^ ρ * L ^ 3 / (40 * C * L ^ κ) := by
          rw [hT₀, hyθρ]; field_simp; ring
  have hyθℓ : (y ^ θ) ^ 2 ≤ (y ^ θ) ^ ℓ := pow_le_pow_right₀ hyθ1 hℓ2
  have hP3 : π₃ ≤ y ^ (ρ - θ) * L ^ 3 / (40 * C * L ^ κ) := by
    have hyρθ : y ^ (ρ - θ) = y ^ ρ / y ^ θ := Real.rpow_sub hy0 ρ θ
    have h2 : π₃ * (y ^ θ) ^ 2 ≤ y ^ θ * y ^ ρ * L ^ 3 / (40 * C * L ^ κ) :=
      le_trans (mul_le_mul_of_nonneg_left hyθℓ hπ₃0) hkey
    have hθpos : 0 < y ^ θ := by linarith
    rw [hyρθ]
    rw [show y ^ ρ / y ^ θ * L ^ 3 / (40 * C * L ^ κ) =
      (y ^ θ * y ^ ρ * L ^ 3 / (40 * C * L ^ κ)) / (y ^ θ) ^ 2 by field_simp]
    rw [le_div_iff₀ (by positivity)]; exact h2
  have hπ₃1 : π₃ ≤ 1 := by
    refine le_trans hP3 ?_
    rw [div_le_one (by positivity)]; exact H2
  have hkeyℓ1 : π₃ * (y ^ θ) ^ (ℓ - 1) ≤ y ^ ρ * L ^ 3 / (40 * C * L ^ κ) := by
    have hθpos : 0 < y ^ θ := by linarith
    have e : (y ^ θ) ^ ℓ = (y ^ θ) ^ (ℓ - 1) * y ^ θ := by rw [← pow_succ]; congr 1; omega
    rw [e] at hkey
    have : π₃ * (y ^ θ) ^ (ℓ - 1) * y ^ θ ≤ y ^ ρ * L ^ 3 / (40 * C * L ^ κ) * y ^ θ := by
      calc π₃ * (y ^ θ) ^ (ℓ - 1) * y ^ θ = π₃ * ((y ^ θ) ^ (ℓ - 1) * y ^ θ) := by ring
        _ ≤ y ^ θ * y ^ ρ * L ^ 3 / (40 * C * L ^ κ) := hkey
        _ = y ^ ρ * L ^ 3 / (40 * C * L ^ κ) * y ^ θ := by ring
    exact le_of_mul_le_mul_right this hθpos

  refine ⟨π₃, hπ₃0, hπ₃1, hT₀eq, hkeyℓ1, hP3, fun F hF => ⟨?_, ?_, ?_⟩⟩
  · exact mul_nonneg hπ₃0 (Finset.sum_nonneg fun q hq =>
      Finset.prod_nonneg fun a ha => (hπU a (Finset.mem_biUnion.2 ⟨q, hF hq, ha⟩)).1)
  · rw [← hT₀eq]
    apply mul_le_mul_of_nonneg_left _ hπ₃0
    exact Finset.sum_le_sum_of_subset_of_nonneg hF (fun q hq _ =>
      Finset.prod_nonneg fun a ha => (hπU a (Finset.mem_biUnion.2 ⟨q, hq, ha⟩)).1)
  · have h1 : (F.card : ℝ) * (2 * (y ^ θ) ^ ℓ / y) ≤ ∑ q ∈ F, ∏ a ∈ A q, π a := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun q hq => hprod_low q (hF hq)
    have h2 : S₀ ≤ (N : ℝ) * (3 * L ^ 4 * (y ^ θ) ^ ℓ / y) := by
      rw [hS₀, hN, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hprod_up
    have hX : 0 ≤ (y ^ θ) ^ ℓ / y := by positivity
    calc 2 * (F.card : ℝ) * T₀ = 2 * (F.card : ℝ) * (π₃ * S₀) := by rw [hT₀eq]
      _ ≤ 2 * (F.card : ℝ) * (π₃ * ((N : ℝ) * (3 * L ^ 4 * (y ^ θ) ^ ℓ / y))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h2 hπ₃0
      _ = 3 * L ^ 4 * N * (π₃ * ((F.card : ℝ) * (2 * (y ^ θ) ^ ℓ / y))) := by ring
      _ ≤ 3 * L ^ 4 * N * (π₃ * ∑ q ∈ F, ∏ a ∈ A q, π a) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h1 hπ₃0
