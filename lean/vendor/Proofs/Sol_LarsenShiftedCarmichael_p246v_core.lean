/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246v_core`, Prove2Me theorem 3bbfee51-1e56-5b08-9d27-c84294237450
  https://prove2.me/theorems/3bbfee51-1e56-5b08-9d27-c84294237450
Submission 9908cf12-b50a-46c1-b09d-ef88ac48dac9 by vincentmele,
  submitted 2026-12-29 21:35 UTC, accepted 2026-12-29 21:38 UTC.
Statement by vincentmele, published 2026-12-29 21:34 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 21:38 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_core`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246v_sumbound

/-!
Larsen's Proposition 2 with abstract hypotheses on the moduli `d`: all but an `ε`-proportion of `d ∈ 𝒟` have
`Σ_{q ≤ x^δ, 2d | q} E(dx, q) < x / log^A x`.

The double sum is at most `K |𝒟| x Φ(x)` (`p246v_sumbound`), and `log^A x · Φ(x) → 0` for `A ≥ 7`: the five terms of
`Φ` are `(1+u)^6/u^{2A}`, `(1+u)² e^{-c√(u-1)}`, `(1+u)² e^{2c√(2u)} x^{-1/4}`, `(1+u)^7 u^{2A} 2^{-g(u)}` with
`g(u) = (c√(u-1) - 2A log u)/(γ log u) ≫ (log u)²`, and `u x^δ/√x` (`u = log x`, `δ ≤ 1/3`). A counting
(Markov) step gives the proportion.
-/

open LarsenShiftedCarmichael Finset Filter Real Asymptotics

namespace PaCore

private lemma ev_pow_exp (n : ℕ) (b : ℝ) (hb : 0 < b) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ u in atTop, u ^ n * Real.exp (-(b * u)) ≤ η := by
  have h := (isLittleO_pow_exp_pos_mul_atTop n hb).bound hη
  filter_upwards [h, eventually_ge_atTop 0] with u hu hu0
  rw [Real.norm_of_nonneg (pow_nonneg hu0 n), Real.norm_of_nonneg (Real.exp_pos _).le] at hu
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact hu

private lemma ev_pow_exp_sqrt (n : ℕ) (b : ℝ) (hb : 0 < b) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ u in atTop, u ^ n * Real.exp (-(b * Real.sqrt u)) ≤ η := by
  have h := Real.tendsto_sqrt_atTop.eventually (ev_pow_exp (2 * n) b hb η hη)
  filter_upwards [h, eventually_ge_atTop 0] with u hu hu0
  have e : Real.sqrt u ^ (2 * n) = u ^ n := by rw [pow_mul, Real.sq_sqrt hu0]
  rw [e] at hu
  exact hu

private lemma ev_logsq (K₀ : ℝ) (hK₀ : 0 < K₀) : ∀ᶠ u in atTop, K₀ * Real.log u ^ 2 ≤ Real.sqrt u := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by positivity : (0 : ℝ) < 1 / K₀)
  filter_upwards [h, eventually_ge_atTop 1] with u hu hu1
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow] at hu
  have h2 := mul_le_mul_of_nonneg_left hu hK₀.le
  rw [← mul_assoc, mul_one_div_cancel hK₀.ne', one_mul] at h2
  exact h2

set_option maxHeartbeats 1000000 in
/-- The five terms, in the variable `u = log x`. -/
private lemma ev_terms (A : ℕ) (hA : 7 ≤ A) (γ δ c η : ℝ) (hγ : 1 ≤ γ) (hδ' : δ ≤ 1 / 3) (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ u in atTop,
      u ^ A * ((1 + u) ^ 6 / u ^ (2 * A)) ≤ η ∧
      u ^ A * ((1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1)))) ≤ η ∧
      u ^ A * ((1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / Real.exp (u * (1 / 4))) ≤ η ∧
      u ^ A * ((1 + u) ^ 7 * u ^ (2 * A) * (1 / 2 : ℝ) ^ ((c * Real.sqrt (u - 1) - 2 * A * Real.log u) /
        (γ * Real.log u))) ≤ η ∧
      u ^ A * (u * Real.exp (u * δ) / Real.exp (u * (1 / 2))) ≤ η := by
  set B : ℝ := (3 * A + 9) / Real.log 2 with hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 < B := by positivity
  have hK₀ : 0 < (γ * B + 2 * A) * 2 / c := by positivity
  filter_upwards [eventually_ge_atTop (max 4 (max (64 / η) (128 / η))),
    ev_pow_exp_sqrt (A + 2) (c / 2) (by positivity) (η / 4) (by positivity),
    ev_pow_exp (A + 2) (1 / 8) (by norm_num) (η / 4) (by positivity),
    ev_pow_exp (A + 1) (1 / 6) (by norm_num) η hη,
    eventually_ge_atTop (576 * c ^ 2),
    eventually_ge_atTop (Real.exp 1),
    ev_logsq ((γ * B + 2 * A) * 2 / c) hK₀] with u hu hb hc8 he6 hu512 hue hlsq
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h1u : 1 + u ≤ 2 * u := by linarith
  have hsu : Real.sqrt u / 2 ≤ Real.sqrt (u - 1) := by
    rw [show Real.sqrt u / 2 = Real.sqrt (u / 4) by
      rw [Real.sqrt_div' u (by norm_num : (0:ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp2 : (1 + u) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1+u)^6 / u^A ≤ 64/u
    have hpos : 0 < u ^ (2 * A) := by positivity
    have e : u ^ A * ((1 + u) ^ 6 / u ^ (2 * A)) = (1 + u) ^ 6 / u ^ A := by
      rw [show 2 * A = A + A by ring, pow_add]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h6 : (1 + u) ^ 6 ≤ (2 * u) ^ 6 := pow_le_pow_left₀ (by linarith) h1u 6
    have h7 : u ^ 7 ≤ u ^ A := pow_le_pow_right₀ hu1 hA
    have hη64 : 64 / η ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
    have h64 : 64 ≤ η * u := by rw [div_le_iff₀ hη] at hη64; linarith
    calc (1 + u) ^ 6 ≤ 64 * u ^ 6 := by nlinarith
      _ ≤ η * u * u ^ 6 := mul_le_mul_of_nonneg_right h64 (by positivity)
      _ = η * u ^ 7 := by ring
      _ ≤ η * u ^ A := mul_le_mul_of_nonneg_left h7 hη.le
  · have hexp : Real.exp (-(c * Real.sqrt (u - 1))) ≤ Real.exp (-(c / 2 * Real.sqrt u)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hsu hc.le
      linarith
    calc u ^ A * ((1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1))))
        ≤ u ^ A * (4 * u ^ 2 * Real.exp (-(c / 2 * Real.sqrt u))) := by
          gcongr
      _ = 4 * (u ^ (A + 2) * Real.exp (-(c / 2 * Real.sqrt u))) := by ring
      _ ≤ 4 * (η / 4) := by linarith
      _ = η := by ring
  · have hsq : 2 * c * Real.sqrt (2 * u) ≤ u / 8 := by
      have h1 : Real.sqrt (2 * u) = Real.sqrt 2 * Real.sqrt u := Real.sqrt_mul (by norm_num) u
      have h2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have h3 : 16 * c * (3 / 2) ≤ Real.sqrt u := by
        rw [Real.le_sqrt (by positivity) hu0.le]; nlinarith
      have h4 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
      rw [h1]
      have h5 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (by positivity : (0 : ℝ) ≤ 2 * c * Real.sqrt u),
        mul_nonneg (sub_nonneg.2 h3) h5]
    have hexp : Real.exp (2 * c * Real.sqrt (2 * u)) / Real.exp (u * (1 / 4)) ≤ Real.exp (-(1 / 8 * u)) := by
      rw [← Real.exp_sub]; apply Real.exp_le_exp.2; linarith
    calc u ^ A * ((1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / Real.exp (u * (1 / 4)))
        = u ^ A * ((1 + u) ^ 2 * (Real.exp (2 * c * Real.sqrt (2 * u)) / Real.exp (u * (1 / 4)))) := by ring
      _ ≤ u ^ A * (4 * u ^ 2 * Real.exp (-(1 / 8 * u))) := by gcongr
      _ = 4 * (u ^ (A + 2) * Real.exp (-(1 / 8 * u))) := by ring
      _ ≤ 4 * (η / 4) := by linarith
      _ = η := by ring
  · -- the exponent `g(u)` is at least `B log u`
    have hlu : 1 ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]; exact hue
    have hg : B * Real.log u ≤ (c * Real.sqrt (u - 1) - 2 * A * Real.log u) / (γ * Real.log u) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (γ * B + 2 * A) * Real.log u ^ 2 ≤ c / 2 * Real.sqrt u := by
        have := hlsq
        have e : (γ * B + 2 * A) * 2 / c * Real.log u ^ 2 = 2 / c * ((γ * B + 2 * A) * Real.log u ^ 2) := by ring
        rw [e] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        have h2c : 0 < 2 / c := by positivity
        have := (le_div_iff₀' h2c).2 this
        rw [div_div_eq_mul_div] at this
        nlinarith
      have h2 : c / 2 * Real.sqrt u ≤ c * Real.sqrt (u - 1) := by
        have := mul_le_mul_of_nonneg_left hsu hc.le; linarith
      have h3 : 2 * A * Real.log u ≤ 2 * A * Real.log u ^ 2 := by
        have : Real.log u ≤ Real.log u ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have e : B * Real.log u * (γ * Real.log u) = γ * B * Real.log u ^ 2 := by ring
      rw [e]
      nlinarith
    have hhalf : (1 / 2 : ℝ) ^ ((c * Real.sqrt (u - 1) - 2 * A * Real.log u) / (γ * Real.log u)) ≤
        1 / u ^ (3 * A + 9) := by
      calc (1 / 2 : ℝ) ^ ((c * Real.sqrt (u - 1) - 2 * A * Real.log u) / (γ * Real.log u))
          ≤ (1 / 2 : ℝ) ^ (B * Real.log u) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hg
        _ = 1 / u ^ (3 * A + 9) := by
            rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, hB]
            have e : -Real.log 2 * ((3 * A + 9) / Real.log 2 * Real.log u) = -(((3 * A + 9 : ℕ) : ℝ) * Real.log u) := by
              field_simp
              push_cast
              ring
            rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hu0, one_div]
    have h7 : (1 + u) ^ 7 ≤ 128 * u ^ 7 := by
      have := pow_le_pow_left₀ (by linarith) h1u 7
      calc (1 + u) ^ 7 ≤ (2 * u) ^ 7 := this
        _ = 128 * u ^ 7 := by ring
    have hη128 : 128 / η ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
    have h128 : 128 ≤ η * u := by rw [div_le_iff₀ hη] at hη128; linarith
    have hpos : 0 < u ^ (3 * A + 9) := by positivity
    calc u ^ A * ((1 + u) ^ 7 * u ^ (2 * A) * (1 / 2 : ℝ) ^ ((c * Real.sqrt (u - 1) - 2 * A * Real.log u) /
          (γ * Real.log u)))
        ≤ u ^ A * (128 * u ^ 7 * u ^ (2 * A) * (1 / u ^ (3 * A + 9))) := by gcongr
      _ = 128 / u ^ 2 := by
          have e : u ^ (3 * A + 9) = u ^ A * u ^ 7 * u ^ (2 * A) * u ^ 2 := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
          rw [e]
          have h1 : u ^ A ≠ 0 := by positivity
          have h2 : u ^ 7 ≠ 0 := by positivity
          have h3 : u ^ (2 * A) ≠ 0 := by positivity
          have h4 : u ^ 2 ≠ 0 := by positivity
          field_simp
      _ ≤ η := by
          rw [div_le_iff₀ (by positivity)]
          have : η * u ≤ η * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
          linarith
  · have hexp : Real.exp (u * δ) / Real.exp (u * (1 / 2)) ≤ Real.exp (-(1 / 6 * u)) := by
      rw [← Real.exp_sub]; apply Real.exp_le_exp.2; nlinarith
    calc u ^ A * (u * Real.exp (u * δ) / Real.exp (u * (1 / 2)))
        = u ^ A * u * (Real.exp (u * δ) / Real.exp (u * (1 / 2))) := by ring
      _ ≤ u ^ A * u * Real.exp (-(1 / 6 * u)) := by gcongr
      _ = u ^ (A + 1) * Real.exp (-(1 / 6 * u)) := by ring
      _ ≤ η := he6

end PaCore

namespace PaCore

private lemma ev_Phi (A : ℕ) (hA : 7 ≤ A) (γ δ c K ε : ℝ) (hγ : 1 ≤ γ) (hδ' : δ ≤ 1 / 3) (hc : 0 < c)
    (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ x in atTop, K * Real.log x ^ A * ((1 + Real.log x) ^ 6 / Real.log x ^ (2 * A) +
            (1 + Real.log x) ^ 2 * Real.exp (-(c * Real.sqrt (Real.log x - 1))) +
            (1 + Real.log x) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * Real.log x)) / x ^ ((1 : ℝ) / 4) +
            (1 + Real.log x) ^ 7 * Real.log x ^ (2 * A) *
              (1 / 2 : ℝ) ^ ((c * Real.sqrt (Real.log x - 1) - 2 * A * Real.log (Real.log x)) /
                (γ * Real.log (Real.log x))) +
            Real.log x * x ^ δ / Real.sqrt x) ≤ ε := by
  set η := ε / (5 * (K + 1)) with hη
  have hηpos : 0 < η := by positivity
  have h := Real.tendsto_log_atTop.eventually (ev_terms A hA γ δ c η hγ hδ' hc hηpos)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  have e1 : x ^ ((1 : ℝ) / 4) = Real.exp (Real.log x * (1 / 4)) := Real.rpow_def_of_pos hx0 _
  have e2 : x ^ δ = Real.exp (Real.log x * δ) := Real.rpow_def_of_pos hx0 _
  have e3 : Real.sqrt x = Real.exp (Real.log x * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
  rw [e1, e2, e3]
  set u := Real.log x
  have hsum : u ^ A * ((1 + u) ^ 6 / u ^ (2 * A) +
      (1 + u) ^ 2 * Real.exp (-(c * Real.sqrt (u - 1))) +
      (1 + u) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * u)) / Real.exp (u * (1 / 4)) +
      (1 + u) ^ 7 * u ^ (2 * A) * (1 / 2 : ℝ) ^ ((c * Real.sqrt (u - 1) - 2 * A * Real.log u) / (γ * Real.log u)) +
      u * Real.exp (u * δ) / Real.exp (u * (1 / 2))) ≤ 5 * η := by
    rw [mul_add, mul_add, mul_add, mul_add]
    linarith only [h1, h2, h3, h4, h5]
  have hK5 : K * (5 * η) ≤ ε := by
    rw [hη]
    have : K * (5 * (ε / (5 * (K + 1)))) = ε * (K / (K + 1)) := by field_simp
    rw [this]
    have : K / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  calc K * u ^ A * _ = K * (u ^ A * _) := by ring
    _ ≤ K * (5 * η) := mul_le_mul_of_nonneg_left hsum hK
    _ ≤ ε := hK5

end PaCore

open PaCore in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246v_core (A : ℕ) (hA : 7 ≤ A) (γ : ℝ) (hγ : 1 ≤ γ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 3)
    (c : ℝ) (hc : 0 < c) (s : ℕ → ℕ)
    (hs : ∀ X : ℕ, vaughanSum (Real.exp (c * Real.sqrt (Real.log X))) (Real.sqrt X) X (s X)
        (fun X' => 1 / X') ≤ 1 / Real.exp (c * Real.sqrt (Real.log X)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (T D₀ : ℝ) (N w : ℕ), Squarefree N →
      (∀ p ∈ N.primeFactors, 3 ≤ p ∧ (p : ℝ) ≤ Real.log x ^ γ) → 2 * w < N.primeFactors.card →
      1 ≤ D₀ → T ≤ Real.sqrt x → x ^ (6 * δ) ≤ D₀ * x →
      (∀ d ∈ (Nat.divisors N).filter (fun d => d.primeFactors.card = w),
          D₀ ≤ (d : ℝ) ∧ (d : ℝ) ≤ T ∧ (d : ℝ) ≤ 2 * (Nat.totient d : ℝ)) →
      (Nat.gcd (s ⌊T * x⌋₊) N : ℝ) < (s ⌊T * x⌋₊ : ℝ) / Real.log x ^ (2 * A) →
      ((((Nat.divisors N).filter fun d => d.primeFactors.card = w).filter fun d : ℕ =>
          ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q <
            x / Real.log x ^ A)).card : ℝ) ≤
        ε * (((Nat.divisors N).filter fun d => d.primeFactors.card = w).card : ℝ) := by
  obtain ⟨K, x₁, hK, hsb⟩ := LarsenShiftedCarmichael.p246v_sumbound A (by omega) γ hγ δ hδ hδ' c hc s hs
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.1 ((ev_Phi A hA γ δ c K ε hγ hδ' hc hK hε).and (eventually_ge_atTop 16))
  refine ⟨max x₁ x₂, fun x hx T D₀ N w hN hp hw hD₀ hT hQD hdprop hgcd => ?_⟩
  have hsum := hsb x (le_of_max_le_left hx) T D₀ N w hN hp hw hD₀ hT hQD hdprop hgcd
  obtain ⟨hΦ, hx16⟩ := hx₂ x (le_of_max_le_right hx)
  classical
  set D := (Nat.divisors N).filter (fun d => d.primeFactors.card = w) with hD
  set S : ℕ → ℝ := fun d => ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q), apError ((d : ℝ) * x) q
    with hS
  set Φ := ((1 + Real.log x) ^ 6 / Real.log x ^ (2 * A) +
            (1 + Real.log x) ^ 2 * Real.exp (-(c * Real.sqrt (Real.log x - 1))) +
            (1 + Real.log x) ^ 2 * Real.exp (2 * c * Real.sqrt (2 * Real.log x)) / x ^ ((1 : ℝ) / 4) +
            (1 + Real.log x) ^ 7 * Real.log x ^ (2 * A) *
              (1 / 2 : ℝ) ^ ((c * Real.sqrt (Real.log x - 1) - 2 * A * Real.log (Real.log x)) /
                (γ * Real.log (Real.log x))) +
            Real.log x * x ^ δ / Real.sqrt x) with hΦdef
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hS0 : ∀ d, 0 ≤ S d := fun d => Finset.sum_nonneg fun q _ => Real.iSup_nonneg fun c => abs_nonneg _
  have hthr : 0 < x / Real.log x ^ A := by positivity
  have hbad : ((D.filter fun d : ℕ => ¬ (S d < x / Real.log x ^ A)).card : ℝ) * (x / Real.log x ^ A) ≤
      ∑ d ∈ D, S d := by
    calc ((D.filter fun d : ℕ => ¬ (S d < x / Real.log x ^ A)).card : ℝ) * (x / Real.log x ^ A)
        = ∑ _d ∈ D.filter (fun d : ℕ => ¬ (S d < x / Real.log x ^ A)), x / Real.log x ^ A := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ D.filter (fun d : ℕ => ¬ (S d < x / Real.log x ^ A)), S d := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_filter] at hd
          exact not_lt.1 hd.2
      _ ≤ ∑ d ∈ D, S d :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d _ _ => hS0 d)
  have hfin : ((D.filter fun d : ℕ => ¬ (S d < x / Real.log x ^ A)).card : ℝ) * (x / Real.log x ^ A) ≤
      (ε * (D.card : ℝ)) * (x / Real.log x ^ A) := by
    refine hbad.trans (hsum.trans ?_)
    have e : ε * (D.card : ℝ) * (x / Real.log x ^ A) = (D.card : ℝ) * x * (ε / Real.log x ^ A) := by ring
    rw [e]
    have hle : K * Φ ≤ ε / Real.log x ^ A := by
      rw [le_div_iff₀ (by positivity)]
      have := hΦ
      linarith only [this, show K * Φ * Real.log x ^ A = K * Real.log x ^ A * Φ by ring]
    have hDx : 0 ≤ (D.card : ℝ) * x := by positivity
    calc K * (D.card : ℝ) * x * Φ = (D.card : ℝ) * x * (K * Φ) := by ring
      _ ≤ (D.card : ℝ) * x * (ε / Real.log x ^ A) := mul_le_mul_of_nonneg_left hle hDx
  exact le_of_mul_le_mul_right hfin hthr
