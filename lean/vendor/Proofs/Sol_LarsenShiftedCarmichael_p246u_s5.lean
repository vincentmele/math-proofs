/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_s5`, Prove2Me theorem 0cd83a8c-1cb5-518c-8e72-f3fc1953c0a6
  https://prove2.me/theorems/0cd83a8c-1cb5-518c-8e72-f3fc1953c0a6
Submission 90050233-314f-4c0f-a387-faba434795f3 by vincentmele,
  submitted 2026-12-30 02:53 UTC, accepted 2026-12-30 02:58 UTC.
Statement by vincentmele, published 2026-12-30 02:16 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:58 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_s5`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246u_lower
import Theorems.Thm_LarsenShiftedCarmichael_p246u_badr
import Theorems.Thm_LarsenShiftedCarmichael_p246u_twoval
import Theorems.Thm_LarsenShiftedCarmichael_p246u_rough_upper
import Theorems.Thm_LarsenShiftedCarmichael_p246u_rint
import Theorems.Thm_LarsenShiftedCarmichael_p246u_cs

/-!
# Lemma 6.2 (Fact S5): many cofactors `k` with many primes `dk + a`

Choose `d*` as a most common residue modulo `q₀` among the `d ∈ 𝒟` that satisfy the Bombieri–Vinogradov condition.
For each such `d ≡ d*`, `p246u_lower` gives `≫ x/log² x` admissible `k` with `dk + a` prime; removing those with an
odd prime factor `ℓ ≡ 1` modulo a prime in `[R₁, R₂]`, modulo `2^T` or modulo a prime of `RL` costs at most a quarter
(`p246u_badr`, `p246u_rint`, and the choice of `T` and `η₀`). So `Σ_k |𝒟^{(k)}| ≫ |𝒟| x / log² x` over the set `𝒦`,
while `|𝒦| ≪ x/log x` (`p246u_rough_upper`) and `Σ_k |𝒟^{(k)}|² ≪ |𝒟|² x log log x / log³ x` (`p246u_badr` at `r = 1`
on the diagonal, `p246u_twoval` off it). The Cauchy–Schwarz step `p246u_cs` gives `≫ x/(log x log log x)` values `k`
with `|𝒟^{(k)}| ≥ |𝒟|/(log x log log x)`.
-/

namespace P246uS5

open Finset

private lemma P_le3 (d : ℕ) (hd : 0 < d) (h : ∏ p ∈ (d * d).primeFactors, (1 + 6 / (p : ℝ)) ≤ 3) :
    ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ ≤ 3 := by
  have e : (d * d).primeFactors = d.primeFactors := by
    rw [Nat.primeFactors_mul hd.ne' hd.ne', Finset.union_self]
  rw [e] at h
  refine le_trans ?_ h
  calc ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 + 6 / (p : ℝ)) := by
        apply Finset.prod_le_prod
        · intro p hp
          have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2
          have : 0 < 1 - 2 / (p : ℝ) := by
            have : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
            linarith
          positivity
        · intro p hp
          have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2
          have h1 : 0 < 1 - 2 / (p : ℝ) := by
            have : 2 / (p : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
            linarith
          rw [inv_le_iff_one_le_mul₀ h1]
          rw [show (1 + 6 / (p : ℝ)) * (1 - 2 / (p : ℝ)) = 1 + (4 * (p : ℝ) - 12) / (p : ℝ) ^ 2 by
            field_simp; ring]
          have : 0 ≤ (4 * (p : ℝ) - 12) / p ^ 2 := by apply div_nonneg; linarith; positivity
          linarith
    _ ≤ ∏ p ∈ d.primeFactors, (1 + 6 / (p : ℝ)) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) (fun p _ => by positivity)
          (fun p _ _ => by have : 0 ≤ 6 / (p : ℝ) := by positivity
                           linarith)

private lemma first_moment (K D : Finset ℕ) (P : ℕ → Finset ℕ) (hP : ∀ k ∈ K, P k ⊆ D) :
    ∑ k ∈ K, ((P k).card : ℝ) = ∑ d ∈ D, ((K.filter fun k => d ∈ P k).card : ℝ) := by
  have h1 : ∀ k ∈ K, ((P k).card : ℝ) = ∑ d ∈ D, (if d ∈ P k then (1 : ℝ) else 0) := by
    intro k hk
    rw [Finset.sum_boole]
    congr 2
    ext d; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hP k hk h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  rw [Finset.sum_boole]

/-- A most common residue. -/
private lemma pigeon (S : Finset ℕ) (q₀ : ℕ) (hq₀ : 0 < q₀) :
    ∃ c ∈ Finset.range q₀, (S.card : ℝ) / q₀ ≤ ((S.filter fun d => d % q₀ = c).card : ℝ) := by
  have hmaps : ∀ d ∈ S, d % q₀ ∈ Finset.range q₀ := fun d _ => Finset.mem_range.2 (Nat.mod_lt _ hq₀)
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hne : (Finset.range q₀).Nonempty := ⟨0, Finset.mem_range.2 hq₀⟩
  have hq : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  apply Finset.exists_le_of_sum_le hne
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (∑ c ∈ Finset.range q₀, ((S.filter fun d => d % q₀ = c).card : ℝ)) = S.card := by
    rw [hsum]; push_cast; rfl
  rw [this]; field_simp; rfl

private lemma alg_eta (C₂ c₁ x L : ℝ) (hC : C₂ ≠ 0) :
    3 * (3 * C₂ * x / L ^ 2 * (c₁ / (36 * C₂))) = c₁ * x / L ^ 2 / 4 := by
  field_simp; ring

private lemma alg_e1 (Dc C₂ x L : ℝ) (hL : L ≠ 0) :
    Dc * (3 * C₂ * x / L ^ 2) = Dc * L * (3 * C₂ * x / L ^ 3) := by
  field_simp

private lemma alg_final (c₁ q₀ C D x L LL : ℝ) (hq : q₀ ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hx : x ≠ 0) (hL : L ≠ 0)
    (hLL : LL ≠ 0) :
    3 * c₁ ^ 2 / (256 * q₀ ^ 2 * C) * x / (L * LL) =
      (3 * c₁ / (8 * q₀) * D * x / L ^ 2) ^ 2 / (4 * (D ^ 2 * (3 * C * LL * x / L ^ 3))) := by
  field_simp; ring

end P246uS5

open P246uS5 Finset in
open Classical in
set_option maxHeartbeats 4000000 in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_s5 (a : ℤ) (ha : a = 1 ∨ a = -1) (q₀ : ℕ) (hq₀ : 0 < q₀) (hq₀e : Even q₀) (a₀ : ℤ)
    (ha₀ : Int.gcd a₀ q₀ = 1) (ha₀' : Int.gcd (a₀ - a) q₀ = 2) (ι δ : ℝ) (hι : 0 < ι)
    (hι' : ι ≤ 1 / 100) (hδ : 4 * ι < δ) (hδ' : δ ≤ 1 / 5) :
    ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (R₁ R₂ : ℝ) (RL D : Finset ℕ),
      Real.log x / Real.log (Real.log x) ^ 3 ≤ R₁ → R₂ ≤ Real.log x * Real.log (Real.log x) ^ 3 →
      (∀ r ∈ RL, r.Prime ∧ r ≠ 2 ∧ (r : ℝ) ≤ x ^ (ι / 2)) → ∑ r ∈ RL, (1 : ℝ) / ((r : ℝ) - 1) ≤ η₀ →
      (∀ d ∈ D, Odd d ∧ (d : ℝ) ≤ x ^ (δ - 4 * ι) ∧ d ≤ 2 * Nat.totient d ∧ Nat.Coprime d q₀) →
      (∀ d ∈ D, ∀ d' ∈ D, ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) ≤ 3) →
      Real.log x ≤ D.card →
      ((D.filter fun d : ℕ => ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q),
          LarsenShiftedCarmichael.apError ((d : ℝ) * x) q < x / Real.log x ^ 10)).card : ℝ) ≤ D.card / 2 →
      ∃ dstar : ℕ, Nat.Coprime dstar q₀ ∧
        c * x / (Real.log x * Real.log (Real.log x)) ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
            ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
            (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
              (∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1) ∧ ¬ 2 ^ T ∣ ℓ - 1 ∧
                ∀ r ∈ RL, ¬ r ∣ ℓ - 1) ∧
            (D.card : ℝ) / (Real.log x * Real.log (Real.log x)) ≤
              ((D.filter fun d => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ)).card : ℝ) := by
  obtain ⟨c₁, hc₁, x₁, hlow⟩ := LarsenShiftedCarmichael.p246u_lower a ha q₀ hq₀ hq₀e a₀ ha₀ ha₀' ι δ hι hι' hδ hδ'
  obtain ⟨C₂, hC₂, x₂, hbadr⟩ := LarsenShiftedCarmichael.p246u_badr a ha ι hι (by linarith)
  obtain ⟨C₃, hC₃, x₃, htwo⟩ := LarsenShiftedCarmichael.p246u_twoval a ha ι hι
  obtain ⟨C₄, hC₄, x₄, hrough⟩ := LarsenShiftedCarmichael.p246u_rough_upper ι hι
  set η' := c₁ / (36 * C₂) with hη'
  have hη'pos : 0 < η' := by positivity
  obtain ⟨x₅, hrint⟩ := LarsenShiftedCarmichael.p246u_rint η' hη'pos
  have hq₀R : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (1 / η') (show (1 : ℝ) < 2 by norm_num)
  refine ⟨3 * c₁ ^ 2 / (256 * q₀ ^ 2 * (C₂ + C₃)), η', by positivity, hη'pos, n₀ + 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by omega
  -- `1/φ(2^T) ≤ η'`
  have hphiT : (1 : ℝ) / (Nat.totient (2 ^ T) : ℝ) ≤ η' := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < T)]
    simp only [Nat.add_one_sub_one, mul_one]
    have h1 : (2 : ℝ) ^ n₀ ≤ ((2 ^ (T - 1) : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : 1 / η' < ((2 ^ (T - 1) : ℕ) : ℝ) := lt_of_lt_of_le hn₀ h1
    have hpos : (0 : ℝ) < ((2 ^ (T - 1) : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    rw [div_lt_iff₀ hη'pos] at h2
    linarith
  set LL₀ := 16 * C₄ * q₀ / (3 * c₁) + 1 with hLL₀
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) (max (max x₅ (Real.exp (Real.exp LL₀)))
    (max (Real.exp (256 / ι ^ 2 + 1)) (((2 : ℝ) ^ T) ^ (2 / ι)))), ?_⟩
  intro x hx R₁ R₂ RL D hR₁ hR₂ hRL hRLsum hD hD3 hDcard hDbad
  -- thresholds
  have hx1' : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx2' : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hx
  have hx3' : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx4' : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx
  have hx5' : x₅ ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx6' : Real.exp (Real.exp LL₀) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx7' : Real.exp (256 / ι ^ 2 + 1) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx8' : ((2 : ℝ) ^ T) ^ (2 / ι) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx6'
  set L := Real.log x with hLdef
  have hLL₀pos : 1 ≤ LL₀ := by have : 0 ≤ 16 * C₄ * q₀ / (3 * c₁) := by positivity
                               linarith
  have hLe : Real.exp LL₀ ≤ L := by have := Real.log_le_log (Real.exp_pos _) hx6'; rwa [Real.log_exp] at this
  have hL1 : 1 ≤ L := le_trans (le_trans hLL₀pos (by have := Real.add_one_le_exp LL₀; linarith)) hLe
  have hLpos : 0 < L := by linarith
  have hk2 : 0 ≤ 3 * C₂ * x / L ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₂.le) hx0.le) (pow_nonneg hLpos.le 2)
  set LL := Real.log L with hLLdef
  have hLLge : LL₀ ≤ LL := by have := Real.log_le_log (Real.exp_pos _) hLe; rwa [Real.log_exp] at this
  have hLL1 : 1 ≤ LL := le_trans hLL₀pos hLLge
  have hLLpos : 0 < LL := by linarith
  have hL256 : 256 / ι ^ 2 + 1 ≤ L := by have := Real.log_le_log (Real.exp_pos _) hx7'; rwa [Real.log_exp] at this
  -- `L (log L)³ ≤ x^{ι/2}` and `2^T ≤ x^{ι/2}`
  have hR₂x : L * LL ^ 3 ≤ x ^ (ι / 2) := by
    have hLL_L : LL ≤ L := by have := Real.log_le_sub_one_of_pos hLpos; linarith
    have h1 : L * LL ^ 3 ≤ L ^ 4 := by
      have := pow_le_pow_left₀ hLLpos.le hLL_L 3
      nlinarith
    have hsq : Real.log L ≤ 2 * Real.sqrt L := by
      have h := Real.log_le_rpow_div hLpos.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at h; linarith
    have hsqL : 16 / ι ≤ Real.sqrt L := by
      rw [show 16 / ι = Real.sqrt ((16 / ι) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      have : (16 / ι) ^ 2 = 256 / ι ^ 2 := by ring
      linarith
    have hsq2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
    have h2 : 4 * Real.log L ≤ ι / 2 * L := by
      have : 8 * Real.sqrt L ≤ ι / 2 * L := by
        have h3 := mul_le_mul_of_nonneg_right hsqL (Real.sqrt_nonneg L)
        rw [hsq2] at h3
        have : 16 / ι * Real.sqrt L * ι = 16 * Real.sqrt L := by field_simp
        nlinarith
      linarith
    have h3 : L ^ 4 = Real.exp (4 * Real.log L) := by
      rw [show 4 * Real.log L = Real.log (L ^ 4) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    have h4 : x ^ (ι / 2) = Real.exp (ι / 2 * L) := by
      rw [Real.rpow_def_of_pos hx0, hLdef]; ring_nf
    rw [h4]; refine h1.trans ?_; rw [h3]; exact Real.exp_le_exp.2 h2
  have h2T : (2 : ℝ) ^ T ≤ x ^ (ι / 2) := by
    have := Real.rpow_le_rpow (by positivity) hx8' (show 0 ≤ ι / 2 by positivity)
    rwa [← Real.rpow_mul (by positivity), show 2 / ι * (ι / 2) = 1 by field_simp, Real.rpow_one] at this
  have hxι1 : 1 < x ^ ι := Real.one_lt_rpow (by
    have : 1 < Real.exp (Real.exp LL₀) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
    linarith) hι
  -- the good `d` and the residue `d*`
  set Dg := D.filter fun d : ℕ => ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q),
      LarsenShiftedCarmichael.apError ((d : ℝ) * x) q < x / Real.log x ^ 10 with hDg
  have hDgcard : (D.card : ℝ) / 2 ≤ Dg.card := by
    have h := Finset.card_filter_add_card_filter_not (s := D) (fun d : ℕ =>
      ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q),
        LarsenShiftedCarmichael.apError ((d : ℝ) * x) q < x / Real.log x ^ 10)
    have h' : ((Dg.card : ℕ) : ℝ) + ((D.filter fun d : ℕ => ¬ (∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter
        (fun q => 2 * d ∣ q), LarsenShiftedCarmichael.apError ((d : ℝ) * x) q < x / Real.log x ^ 10)).card : ℝ) =
        D.card := by exact_mod_cast h
    linarith
  obtain ⟨dstar, hdsr, hDs⟩ := pigeon Dg q₀ hq₀
  set Ds := Dg.filter fun d => d % q₀ = dstar with hDsdef
  have hDscard : (D.card : ℝ) / (2 * q₀) ≤ Ds.card := by
    calc (D.card : ℝ) / (2 * q₀) = (D.card / 2) / q₀ := by ring
      _ ≤ Dg.card / q₀ := div_le_div_of_nonneg_right hDgcard hq₀R.le
      _ ≤ _ := hDs
  have hDpos : (0 : ℝ) < D.card := lt_of_lt_of_le hLpos hDcard
  have hDsne : Ds.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Ds.card := lt_of_lt_of_le (div_pos hDpos (mul_pos two_pos hq₀R)) hDscard
    exact_mod_cast this
  have hDsmem : ∀ d ∈ Ds, d ∈ D ∧ d % q₀ = dstar ∧
      ∑ q ∈ (Finset.Icc 1 ⌊x ^ δ⌋₊).filter (fun q => 2 * d ∣ q),
        LarsenShiftedCarmichael.apError ((d : ℝ) * x) q < x / Real.log x ^ 10 := by
    intro d hd
    have h1 := Finset.mem_filter.1 hd
    have h2 := Finset.mem_filter.1 h1.1
    exact ⟨h2.1, h1.2, h2.2⟩
  have hdstar : Nat.Coprime dstar q₀ := by
    obtain ⟨d, hd⟩ := hDsne
    obtain ⟨hdD, hdm, _⟩ := hDsmem d hd
    rw [← hdm]; exact (ZMod.coprime_mod_iff_coprime d q₀).2 (hD d hdD).2.2.2
  refine ⟨dstar, hdstar, ?_⟩
  -- the cofactor set and the pools
  set K := (Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
      ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
      (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
        (∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1) ∧ ¬ 2 ^ T ∣ ℓ - 1 ∧
          ∀ r ∈ RL, ¬ r ∣ ℓ - 1) with hK
  set Pk : ℕ → Finset ℕ := fun k => D.filter fun d => d ≡ dstar [MOD q₀] ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime
    with hPk
  have hPkD : ∀ k ∈ K, Pk k ⊆ D := fun k _ => Finset.filter_subset _ _
  have hgoal : ((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
      ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
      (∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
        (∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1) ∧ ¬ 2 ^ T ∣ ℓ - 1 ∧
          ∀ r ∈ RL, ¬ r ∣ ℓ - 1) ∧
      (D.card : ℝ) / (Real.log x * Real.log (Real.log x)) ≤ ((Pk k).card : ℝ)) =
      K.filter fun k => (D.card : ℝ) / (L * LL) ≤ ((Pk k).card : ℝ) := by
    rw [hK, Finset.filter_filter]
    apply Finset.filter_congr; intro k _; tauto
  rw [hgoal]
  -- the per-`d` count
  have hP3 : ∀ d ∈ D, ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (1 - 2 / (p : ℝ))⁻¹ ≤ 3 :=
    fun d hd => P_le3 d (hD d hd).1.pos (hD3 d hd d hd)
  set S1 := (Finset.Icc 1 ⌊R₂⌋₊).filter (fun r : ℕ => r.Prime ∧ R₁ ≤ (r : ℝ)) with hS1
  have hS1sum := hrint x hx5' R₁ R₂ hR₁ hR₂
  have hrx : ∀ r ∈ S1, (r : ℝ) ≤ x ^ (ι / 2) := by
    intro r hr
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1).2
    have h1 : (r : ℝ) ≤ R₂ := le_trans (by exact_mod_cast this) (Nat.floor_le (by
      by_contra h; push Not at h; rw [Nat.floor_of_nonpos h.le] at this
      have := (Finset.mem_filter.1 hr).2.1.two_le; omega))
    linarith
  set bad : ℕ → ℕ → Finset ℕ := fun d r => (Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧
      x ^ ι < ((k / 2).minFac : ℝ) ∧ ¬ (k / 2).Prime ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
      ∃ ℓ ∈ k.primeFactors, ℓ ≠ 2 ∧ r ∣ ℓ - 1 with hbad
  have hbadcard : ∀ d ∈ D, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ x ^ (ι / 2) →
      ((bad d r).card : ℝ) ≤ 3 * C₂ * x / L ^ 2 * (1 / (Nat.totient r : ℝ)) := by
    intro d hd r hr1 hrx'
    have h1 := hbadr x hx2' d r (hD d hd).1.pos hr1 hrx'
    have hphi : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr1
    calc ((bad d r).card : ℝ) ≤ _ := h1
      _ ≤ C₂ * 3 * x / (Nat.totient r * L ^ 2) := by
          apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hLpos.le 2))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP3 d hd) hC₂.le) hx0.le
      _ = _ := by ring
  have hphiprime : ∀ r : ℕ, r.Prime → (Nat.totient r : ℝ) = (r : ℝ) - 1 := by
    intro r hr
    rw [Nat.totient_prime hr, Nat.cast_sub hr.one_lt.le, Nat.cast_one]
  have hcount : ∀ d ∈ Ds, 3 / 4 * (c₁ * x / L ^ 2) ≤ ((K.filter fun k => d ∈ Pk k).card : ℝ) := by
    intro d hd
    obtain ⟨hdD, hdm, hdBV⟩ := hDsmem d hd
    obtain ⟨hodd, hdx, hdphi, hdq⟩ := hD d hdD
    have hdd : d ≡ dstar [MOD q₀] := by rw [← hdm]; exact (Nat.mod_modEq d q₀).symm
    have hl := hlow x hx1' d dstar hodd hdx hdphi hdq hdd hdBV
    -- the admissible `k` lie in `K` or in a bad set
    have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
        ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
        (((d * k : ℕ) : ℤ) + a).natAbs.Prime) ⊆
        (K.filter fun k => d ∈ Pk k) ∪ ((S1.biUnion (bad d) ∪ bad d (2 ^ T)) ∪ RL.biUnion (bad d)) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkI, hev, hmin, hnp, hcong, hpr⟩ := hk
      by_cases hR : ∀ ℓ ∈ k.primeFactors, ℓ ≠ 2 →
          (∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1) ∧ ¬ 2 ^ T ∣ ℓ - 1 ∧
            ∀ r ∈ RL, ¬ r ∣ ℓ - 1
      · apply Finset.mem_union_left
        rw [Finset.mem_filter, hK, Finset.mem_filter]
        exact ⟨⟨hkI, hev, hmin, hnp, hcong, hR⟩, Finset.mem_filter.2 ⟨hdD, hdd, hpr⟩⟩
      · apply Finset.mem_union_right
        push Not at hR
        obtain ⟨ℓ, hℓ, hℓ2, hfail⟩ := hR
        have hmk : ∀ r : ℕ, r ∣ ℓ - 1 → k ∈ bad d r := fun r hr =>
          Finset.mem_filter.2 ⟨hkI, hev, hmin, hnp, hpr, ℓ, hℓ, hℓ2, hr⟩
        by_cases h1 : ∀ r : ℕ, r.Prime → R₁ ≤ (r : ℝ) → (r : ℝ) ≤ R₂ → ¬ r ∣ ℓ - 1
        · by_cases h2 : ¬ 2 ^ T ∣ ℓ - 1
          · obtain ⟨r, hr, hrd⟩ := hfail h1 h2
            exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, hr, hmk r hrd⟩)
          · push Not at h2
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmk _ h2))
        · push Not at h1
          obtain ⟨r, hrp, hr1, hr2, hrd⟩ := h1
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨r, ?_, hmk r hrd⟩))
          rw [hS1, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hrp.one_lt.le, Nat.le_floor hr2⟩, hrp, hr1⟩
    have hcard := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (K.filter fun k => d ∈ Pk k)
      ((S1.biUnion (bad d) ∪ bad d (2 ^ T)) ∪ RL.biUnion (bad d))
    have hu2 := Finset.card_union_le (S1.biUnion (bad d) ∪ bad d (2 ^ T)) (RL.biUnion (bad d))
    have hu3 := Finset.card_union_le (S1.biUnion (bad d)) (bad d (2 ^ T))
    have hb1 := Finset.card_biUnion_le (s := S1) (t := bad d)
    have hb2 := Finset.card_biUnion_le (s := RL) (t := bad d)
    have hs1 : (∑ r ∈ S1, ((bad d r).card : ℝ)) ≤ 3 * C₂ * x / L ^ 2 * η' := by
      calc (∑ r ∈ S1, ((bad d r).card : ℝ)) ≤ ∑ r ∈ S1, 3 * C₂ * x / L ^ 2 * (1 / ((r : ℝ) - 1)) := by
            apply Finset.sum_le_sum; intro r hr
            have hrp := (Finset.mem_filter.1 hr).2.1
            have := hbadcard d hdD r hrp.one_lt.le (hrx r hr)
            rwa [hphiprime r hrp] at this
        _ = 3 * C₂ * x / L ^ 2 * ∑ r ∈ S1, (1 / ((r : ℝ) - 1)) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hS1sum hk2
    have hs2 : (∑ r ∈ RL, ((bad d r).card : ℝ)) ≤ 3 * C₂ * x / L ^ 2 * η' := by
      calc (∑ r ∈ RL, ((bad d r).card : ℝ)) ≤ ∑ r ∈ RL, 3 * C₂ * x / L ^ 2 * (1 / ((r : ℝ) - 1)) := by
            apply Finset.sum_le_sum; intro r hr
            have hrp := (hRL r hr).1
            have := hbadcard d hdD r hrp.one_lt.le (hRL r hr).2.2
            rwa [hphiprime r hrp] at this
        _ = 3 * C₂ * x / L ^ 2 * ∑ r ∈ RL, (1 / ((r : ℝ) - 1)) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hRLsum hk2
    have hs3 : ((bad d (2 ^ T)).card : ℝ) ≤ 3 * C₂ * x / L ^ 2 * η' := by
      refine (hbadcard d hdD (2 ^ T) (Nat.one_le_two_pow) (by push_cast; exact h2T)).trans ?_
      exact mul_le_mul_of_nonneg_left hphiT hk2
    have hsum : (((S1.biUnion (bad d) ∪ bad d (2 ^ T)) ∪ RL.biUnion (bad d)).card : ℝ) ≤
        3 * (3 * C₂ * x / L ^ 2 * η') := by
      have h : ((S1.biUnion (bad d) ∪ bad d (2 ^ T)) ∪ RL.biUnion (bad d)).card ≤
          (∑ r ∈ S1, (bad d r).card) + (bad d (2 ^ T)).card + ∑ r ∈ RL, (bad d r).card := by omega
      have h' : (((S1.biUnion (bad d) ∪ bad d (2 ^ T)) ∪ RL.biUnion (bad d)).card : ℝ) ≤
          (∑ r ∈ S1, ((bad d r).card : ℝ)) + ((bad d (2 ^ T)).card : ℝ) + ∑ r ∈ RL, ((bad d r).card : ℝ) := by
        exact_mod_cast h
      linarith
    have hη3 : 3 * (3 * C₂ * x / L ^ 2 * η') = c₁ * x / L ^ 2 / 4 := by
      rw [hη']; exact alg_eta C₂ c₁ x L hC₂.ne'
    have : (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
        ¬ (k / 2).Prime ∧ ((dstar * k : ℕ) : ℤ) ≡ a₀ - a [ZMOD q₀] ∧
        (((d * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ≤
        ((K.filter fun k => d ∈ Pk k).card : ℝ) +
          (((S1.biUnion (bad d) ∪ bad d (2 ^ T)) ∪ RL.biUnion (bad d)).card : ℝ) := by
      exact_mod_cast hcard.trans hu1
    linarith
  -- the first moment
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 * c₁ / (8 * q₀) * D.card * x / L ^ 2 := ⟨_, rfl⟩
  have hAle : A ≤ ∑ k ∈ K, ((Pk k).card : ℝ) := by
    rw [first_moment K D Pk hPkD]
    have hDsD : Ds ⊆ D := fun d hd => (hDsmem d hd).1
    calc A ≤ (Ds.card : ℝ) * (3 / 4 * (c₁ * x / L ^ 2)) := by
          rw [hA]
          have h := mul_le_mul_of_nonneg_right hDscard (show 0 ≤ 3 / 4 * (c₁ * x / L ^ 2) from mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hc₁.le hx0.le) (pow_nonneg hLpos.le 2)))
          calc 3 * c₁ / (8 * q₀) * D.card * x / L ^ 2 = (D.card : ℝ) / (2 * q₀) * (3 / 4 * (c₁ * x / L ^ 2)) := by
                ring
            _ ≤ _ := h
      _ = ∑ d ∈ Ds, 3 / 4 * (c₁ * x / L ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Ds, ((K.filter fun k => d ∈ Pk k).card : ℝ) := Finset.sum_le_sum hcount
      _ ≤ ∑ d ∈ D, ((K.filter fun k => d ∈ Pk k).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hDsD (fun _ _ _ => Nat.cast_nonneg _)
  -- `|𝒦| ≪ x / log x`
  have hKle : (K.card : ℝ) ≤ C₄ * x / L := by
    have hinj : Set.InjOn (fun k => k / 2) (K : Set ℕ) := by
      intro k hk k' hk' he
      simp only at he
      rw [Finset.mem_coe, hK, Finset.mem_filter] at hk hk'
      have h1 := Nat.two_mul_div_two_of_even hk.2.1
      have h2 := Nat.two_mul_div_two_of_even hk'.2.1
      omega
    have himg : K.image (fun k => k / 2) ⊆ (Finset.Icc 1 ⌊x⌋₊).filter fun n => x ^ ι < (n.minFac : ℝ) := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨k, hk, rfl⟩ := hn
      rw [hK, Finset.mem_filter, Finset.mem_Icc] at hk
      have h1 := Nat.two_mul_div_two_of_even hk.2.1
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hk.2.2.1⟩
    have h1 : K.card = (K.image (fun k => k / 2)).card := (Finset.card_image_of_injOn hinj).symm
    have h2 := Finset.card_le_card himg
    have h3 := hrough x hx4'
    have : (K.card : ℝ) ≤ (((Finset.Icc 1 ⌊x⌋₊).filter fun n => x ^ ι < (n.minFac : ℝ)).card : ℝ) := by
      exact_mod_cast h1 ▸ h2
    linarith
  -- the second moment
  have hx2ι : (2 : ℝ) ≤ x ^ ι := by
    have h1 : (2 : ℝ) ≤ 2 ^ T := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) hT1
    have h2 : x ^ (ι / 2) ≤ x ^ ι := Real.rpow_le_rpow_of_exponent_le (by
      have : 1 < Real.exp (Real.exp LL₀) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
      linarith) (by linarith)
    linarith
  have hdx1 : ∀ d ∈ D, (d : ℝ) ≤ x := by
    intro d hd
    have h1 := (hD d hd).2.1
    have h2 : x ^ (δ - 4 * ι) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by
      have : 1 < Real.exp (Real.exp LL₀) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
      linarith) (by linarith)
    rw [Real.rpow_one] at h2; linarith
  have hpair : ∀ d ∈ D, ∀ d' ∈ D, ((K.filter fun k => d ∈ Pk k ∧ d' ∈ Pk k).card : ℝ) ≤
      (if d = d' then 3 * C₂ * x / L ^ 2 else 0) + 3 * C₃ * LL * x / L ^ 3 := by
    intro d hd d' hd'
    have hnn : (0 : ℝ) ≤ 3 * C₃ * LL * x / L ^ 3 := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₃.le) hLLpos.le) hx0.le) (pow_nonneg hLpos.le 3)
    by_cases hdd : d = d'
    · subst hdd
      rw [if_pos rfl]
      have hsub : (K.filter fun k => d ∈ Pk k ∧ d ∈ Pk k) ⊆ bad d 1 := by
        intro k hk
        rw [Finset.mem_filter, hK, Finset.mem_filter] at hk
        obtain ⟨⟨hkI, hev, hmin, hnp, _, _⟩, hdP, _⟩ := hk
        have hpr := (Finset.mem_filter.1 hdP).2.2
        have hk1 : k / 2 ≠ 1 := by
          intro h; rw [h, Nat.minFac_one, Nat.cast_one] at hmin; linarith
        have hℓp := Nat.minFac_prime hk1
        have hℓk : (k / 2).minFac ∣ k :=
          (Nat.minFac_dvd _).trans ⟨2, by have := Nat.two_mul_div_two_of_even hev; omega⟩
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hkI).1; omega
        have hℓ2 : (k / 2).minFac ≠ 2 := by
          intro h; rw [h] at hmin; push_cast at hmin; linarith
        exact Finset.mem_filter.2 ⟨hkI, hev, hmin, hnp, hpr, (k / 2).minFac,
          Nat.mem_primeFactors.2 ⟨hℓp, hℓk, hk0⟩, hℓ2, one_dvd _⟩
      have h1 := hbadcard d hd 1 le_rfl (by
        have : (1 : ℝ) ≤ x ^ (ι / 2) := Real.one_le_rpow (by
          have : 1 < Real.exp (Real.exp LL₀) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
          linarith) (div_nonneg hι.le (by norm_num))
        exact_mod_cast this)
      rw [Nat.totient_one, Nat.cast_one, div_one, mul_one] at h1
      have h2 : ((K.filter fun k => d ∈ Pk k ∧ d ∈ Pk k).card : ℝ) ≤ ((bad d 1).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      linarith
    · rw [if_neg hdd, zero_add]
      have hsub : (K.filter fun k => d ∈ Pk k ∧ d' ∈ Pk k) ⊆ (Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧
          x ^ ι < ((k / 2).minFac : ℝ) ∧ (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧
          (((d' * k : ℕ) : ℤ) + a).natAbs.Prime := by
        intro k hk
        rw [Finset.mem_filter, hK, Finset.mem_filter] at hk
        obtain ⟨⟨hkI, hev, hmin, _, _, _⟩, hdP, hd'P⟩ := hk
        exact Finset.mem_filter.2 ⟨hkI, hev, hmin, (Finset.mem_filter.1 hdP).2.2, (Finset.mem_filter.1 hd'P).2.2⟩
      have h1 := htwo x hx3' d d' (hD d hd).1.pos (hD d' hd').1.pos hdd (hdx1 d hd) (hdx1 d' hd')
      have h2 : ((K.filter fun k => d ∈ Pk k ∧ d' ∈ Pk k).card : ℝ) ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
            (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧ (((d' * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      refine h2.trans (h1.trans ?_)
      have h3 := hD3 d hd d' hd'
      apply div_le_div_of_nonneg_right _ (pow_nonneg hLpos.le 3)
      apply mul_le_mul_of_nonneg_right _ hx0.le
      apply mul_le_mul_of_nonneg_right _ hLLpos.le
      have : C₃ * ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) ≤ C₃ * 3 := mul_le_mul_of_nonneg_left h3 hC₃.le
      linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (D.card : ℝ) ^ 2 * (3 * (C₂ + C₃) * LL * x / L ^ 3) := ⟨_, rfl⟩
  have hEle : ∑ d ∈ D, ∑ d' ∈ D, ((K.filter fun k => d ∈ Pk k ∧ d' ∈ Pk k).card : ℝ) ≤ E := by
    have h1 : ∑ d ∈ D, ∑ d' ∈ D, ((K.filter fun k => d ∈ Pk k ∧ d' ∈ Pk k).card : ℝ) ≤
        ∑ d ∈ D, ∑ d' ∈ D, ((if d = d' then 3 * C₂ * x / L ^ 2 else 0) + 3 * C₃ * LL * x / L ^ 3) :=
      Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun d' hd' => hpair d hd d' hd'
    have h2 : ∑ d ∈ D, ∑ d' ∈ D, ((if d = d' then 3 * C₂ * x / L ^ 2 else 0) + 3 * C₃ * LL * x / L ^ 3) =
        D.card * (3 * C₂ * x / L ^ 2) + (D.card : ℝ) ^ 2 * (3 * C₃ * LL * x / L ^ 3) := by
      have hin : ∀ d ∈ D, ∑ d' ∈ D, ((if d = d' then 3 * C₂ * x / L ^ 2 else 0) + 3 * C₃ * LL * x / L ^ 3) =
          3 * C₂ * x / L ^ 2 + D.card * (3 * C₃ * LL * x / L ^ 3) := by
        intro d hd
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hd, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
      ring
    have h3 : (D.card : ℝ) * (3 * C₂ * x / L ^ 2) ≤ (D.card : ℝ) ^ 2 * (3 * C₂ * LL * x / L ^ 3) := by
      have e1 : (D.card : ℝ) * (3 * C₂ * x / L ^ 2) = (D.card : ℝ) * L * (3 * C₂ * x / L ^ 3) :=
        alg_e1 _ _ _ _ hLpos.ne'
      have e2 : (D.card : ℝ) ^ 2 * (3 * C₂ * LL * x / L ^ 3) = (D.card : ℝ) * D.card * LL * (3 * C₂ * x / L ^ 3) := by
        ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₂.le) hx0.le) (pow_nonneg hLpos.le 3))
      have h4 : (D.card : ℝ) * L ≤ (D.card : ℝ) * D.card := mul_le_mul_of_nonneg_left hDcard (Nat.cast_nonneg _)
      have h5 : (D.card : ℝ) * D.card ≤ (D.card : ℝ) * D.card * LL := le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hLL1
      exact h4.trans h5
    rw [hE]
    have e3 : (D.card : ℝ) ^ 2 * (3 * (C₂ + C₃) * LL * x / L ^ 3) =
        (D.card : ℝ) ^ 2 * (3 * C₂ * LL * x / L ^ 3) + (D.card : ℝ) ^ 2 * (3 * C₃ * LL * x / L ^ 3) := by ring
    rw [e3]
    linarith only [h1, h2, h3]
  -- Cauchy–Schwarz
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (D.card : ℝ) / (L * LL) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (Nat.cast_nonneg _) (mul_pos hLpos hLLpos).le
  have hBθ : C₄ * x / L * θ ≤ A / 2 := by
    have hLLb : 16 * C₄ * q₀ / (3 * c₁) ≤ LL := by linarith only [hLLge, hLL₀]
    rw [div_le_iff₀ (mul_pos (by norm_num) hc₁)] at hLLb
    have key : C₄ / LL ≤ 3 * c₁ / (16 * q₀) := by
      rw [div_le_div_iff₀ hLLpos (mul_pos (by norm_num) hq₀R)]; linarith only [hLLb]
    calc C₄ * x / L * θ = (C₄ / LL) * ((D.card : ℝ) * x / L ^ 2) := by rw [hθ]; ring
      _ ≤ (3 * c₁ / (16 * q₀)) * ((D.card : ℝ) * x / L ^ 2) := mul_le_mul_of_nonneg_right key (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hx0.le) (pow_nonneg hLpos.le 2))
      _ = A / 2 := by rw [hA]; ring
  have hApos : 0 < A := by rw [hA]; exact div_pos (mul_pos (mul_pos (div_pos (mul_pos (by norm_num) hc₁) (mul_pos (by norm_num) hq₀R)) hDpos) hx0) (pow_pos hLpos 2)
  have hcs := LarsenShiftedCarmichael.p246u_cs K D Pk hPkD A (C₄ * x / L) E θ hAle hKle hEle hθ0 hBθ hApos
  have hfinal : 3 * c₁ ^ 2 / (256 * q₀ ^ 2 * (C₂ + C₃)) * x / (L * LL) = A ^ 2 / (4 * E) := by
    rw [hA, hE]
    exact alg_final c₁ q₀ (C₂ + C₃) D.card x L LL hq₀R.ne' (add_pos hC₂ hC₃).ne' hDpos.ne' hx0.ne' hLpos.ne' hLLpos.ne'
  rw [hfinal]
  rw [hθ] at hcs
  exact hcs
