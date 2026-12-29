/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210n_root_pool`, Prove2Me theorem 69f80bf4-7fd3-5a8a-bca9-f0b3d69bdca5
  https://prove2.me/theorems/69f80bf4-7fd3-5a8a-bca9-f0b3d69bdca5
Submission af09f563-94f0-4c6e-af30-a626fc982754 by vincentmele,
  submitted 2026-12-24 17:29 UTC, accepted 2026-12-24 17:30 UTC.
Statement by vincentmele, published 2026-12-24 17:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:30 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210n_root_pool`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_prime_in_class
import Theorems.Thm_ACarmichael_lcm_smooth_bound
import Theorems.Thm_ACarmichael_primeCounting_le
import Theorems.Thm_ACarmichael_card_large_prime_divisors
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_lcm_log (σ : ℝ) (hσ : 0 < σ) :
    ∃ K₁ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ (f : ℕ → ℕ) (P : Finset ℕ),
      (∀ p ∈ P, 2 ≤ f p ∧ (f p : ℝ) ≤ 2 * x ^ 4 ∧ ∀ q ∈ (f p).primeFactors, (q : ℝ) ≤ x ^ σ) →
      Real.log (P.lcm f : ℕ) ≤ K₁ * x ^ σ := by
  obtain ⟨C₀, hC₀, hπ⟩ := ACarmichael.primeCounting_le
  refine ⟨5 * C₀ / σ, ?_⟩
  filter_upwards [(tendsto_rpow_atTop hσ).eventually_ge_atTop 2, eventually_ge_atTop (2 : ℝ)]
    with x hxσ hx2 f P hP
  have hxpos : 0 < x := by linarith
  have hy0 : 0 ≤ x ^ σ := by positivity
  have hB : 1 ≤ 2 * x ^ 4 := by nlinarith [pow_pos hxpos 4, one_le_pow₀ (by linarith : 1 ≤ x) (n := 4)]
  have h := ACarmichael.lcm_smooth_bound P f (x ^ σ) (2 * x ^ 4) hy0 hB
    (fun s hs => ⟨by have := (hP s hs).1; omega, (hP s hs).2.1, (hP s hs).2.2⟩)
  refine h.trans ?_
  have hπ' := hπ (x ^ σ) hxσ
  have hlogy : Real.log (x ^ σ) = σ * Real.log x := Real.log_rpow hxpos σ
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : Real.log (2 * x ^ 4) ≤ 5 * Real.log x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    push_cast; linarith
  have hl2pos : 0 ≤ Real.log (2 * x ^ 4) := Real.log_nonneg hB
  calc (Nat.primeCounting ⌊x ^ σ⌋₊ : ℝ) * Real.log (2 * x ^ 4)
      ≤ (C₀ * x ^ σ / Real.log (x ^ σ)) * (5 * Real.log x) :=
        mul_le_mul hπ' hl2 hl2pos (by rw [hlogy]; positivity)
    _ = 5 * C₀ / σ * x ^ σ := by rw [hlogy]; field_simp

private theorem p210n_coprime_lcm (f : ℕ → ℕ) (hfcop : ∀ p, 1 ≤ p → Nat.Coprime p (f p))
    (P : Finset ℕ) (g : ℕ) (hP : ∀ p ∈ P, 1 ≤ p ∧ g ≡ p [MOD f p]) :
    Nat.Coprime g (P.lcm f) := by
  have h1 : Nat.Coprime g (∏ p ∈ P, f p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hp1, hg⟩ := hP p hp
    have := hg.gcd_eq
    unfold Nat.Coprime
    rw [this]; exact hfcop p hp1
  exact Nat.Coprime.coprime_dvd_right (Finset.lcm_dvd_prod P f) h1

private theorem p210n_prune (M : ℕ) (hM : M ≠ 0) (r : ℝ) (hr : 1 < r) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ r < (p : ℝ)) :
    ((P.filter (fun p => p ∣ M)).card : ℝ) * Real.log r ≤ Real.log M := by
  refine le_trans ?_ (ACarmichael.card_large_prime_divisors M hM r hr)
  have : (P.filter (fun p => p ∣ M)).card ≤ (M.primeFactors.filter (fun p : ℕ => r < p)).card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Nat.mem_primeFactors.2 ⟨(hP p hp.1).1, hp.2, hM⟩, (hP p hp.1).2⟩
  have hl : 0 ≤ Real.log r := Real.log_nonneg hr.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hl

open Classical in
private theorem p210n_pool_P0 (C : ℕ → Prop) (f : ℕ → ℕ) (σ x : ℝ) :
    ∃ P₀ : Finset ℕ, (∀ p ∈ P₀, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ C p ∧
        ∀ ℓ ∈ (f p).primeFactors, (ℓ : ℝ) ≤ x ^ σ) ∧
      (P₀.card : ℝ) = (smoothPrimeCount C f σ x : ℝ) := by
  refine ⟨(Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
    C p ∧ ∀ ℓ ∈ (f p).primeFactors, (ℓ : ℝ) ≤ x ^ σ), ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.1 hp).2
  · unfold smoothPrimeCount
    have : {p : ℕ | p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ C p ∧
        ∀ ℓ ∈ (f p).primeFactors, (ℓ : ℝ) ≤ x ^ σ} =
        ↑((Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧
          C p ∧ ∀ ℓ ∈ (f p).primeFactors, (ℓ : ℝ) ≤ x ^ σ)) := by
      ext p
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨Nat.lt_succ_of_le (Nat.le_floor h3), h1, h2, h3, h4, h5⟩
      · rintro ⟨_, h⟩; exact h
    rw [this, Set.ncard_coe_finset]

private theorem p210n_logpow1 (σ : ℝ) (hσ : 0 < σ) : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ σ := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (1 : ℝ) hσ).bound one_pos,
    eventually_ge_atTop (1 : ℝ)] with x hx h1
  have hl : 0 ≤ Real.log x := Real.log_nonneg h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_one] at hx
  linarith

private theorem p210n_pool_p0 (x L p₀ K₁ σ : ℝ) (hx6 : 6 ≤ x) (hxσ : 1 ≤ x ^ σ) (hL : 2 ≤ L)
    (hlx : Real.log x ≤ x ^ σ) (hLlog : Real.log L ≤ K₁ * x ^ σ)
    (hlo : (L * x) ^ 6 / 2 < p₀) (hhi : p₀ < (L * x) ^ 6) :
    x < p₀ ∧ Real.log p₀ ≤ 6 * (|K₁| + 1) * x ^ σ := by
  have hxpos : 0 < x := by linarith
  have hLx : 2 ≤ L * x := by nlinarith
  have h6 : L * x ≤ (L * x) ^ 6 := by
    calc L * x = (L * x) ^ 1 := (pow_one _).symm
      _ ≤ (L * x) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLx0 : 0 < L * x := by linarith
  refine ⟨by nlinarith, ?_⟩
  have hp0 : 0 < p₀ := by have : 0 < (L * x) ^ 6 / 2 := by positivity
                          linarith
  calc Real.log p₀ ≤ Real.log ((L * x) ^ 6) := Real.log_le_log hp0 hhi.le
    _ = 6 * (Real.log L + Real.log x) := by
        rw [Real.log_pow, Real.log_mul (by linarith) hxpos.ne']; push_cast; ring
    _ ≤ 6 * (|K₁| + 1) * x ^ σ := by
        have : K₁ * x ^ σ ≤ |K₁| * x ^ σ := mul_le_mul_of_nonneg_right (le_abs_self K₁) (by linarith)
        nlinarith

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_p210n_root_pool (hGRH : ABCarmichael.GRHStatement) (f : ℕ → ℕ) (C : ℕ → Prop) (r c : ℕ)
    (hf0 : ∀ p, 3 ≤ p → 2 ≤ f p) (hfle : ∀ p, f p ≤ 2 * p ^ 4)
    (hfcop : ∀ p, 1 ≤ p → Nat.Coprime p (f p))
    (hfmod : ∀ a b, 1 ≤ b → a ≡ b [MOD f b] → f b ∣ f a)
    (hrc : ∀ p, C p → r ∣ f p ∧ p % r = c)
    (hcompat : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ P₀ : Finset ℕ,
      (∀ p ∈ P₀, p.Prime ∧ (p : ℝ) ≤ x ∧ C p) → ∃ P₁ : Finset ℕ, P₁ ⊆ P₀ ∧
        x ^ (-ε) * (P₀.card : ℝ) ≤ (P₁.card : ℝ) ∧ ∃ g : ℕ, ∀ p ∈ P₁, g ≡ p [MOD f p])
    (σ β ε : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (hε : 0 < ε)
    (h1 : σ + β + 3 * ε < 1 / 2) (hS : SmoothSupply C f σ β) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, ∃ (P : Finset ℕ) (p₀ : ℕ), p₀.Prime ∧ x < p₀ ∧
      Real.log p₀ ≤ K * x ^ σ ∧ 2 ≤ f p₀ ∧ Real.log (f p₀) ≤ K * x ^ σ ∧
      x ^ (1 - (β + 3 * ε)) ≤ (P.card : ℝ) ∧ p₀ % r = c ∧
      ∀ p ∈ P, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ Nat.Coprime p (f p₀) ∧
        f p ∣ f p₀ ∧ p₀ ≡ p [MOD f p] ∧ p % r = c := by
  obtain ⟨K₁, hK₁⟩ := p210n_lcm_log σ hσ
  obtain ⟨Z₀, hZ₀⟩ := prime_in_class hGRH
  obtain ⟨X₀, hX₀⟩ := hcompat ε hε
  set K₂ : ℝ := 24 * (|K₁| + 1) + 1 with hK₂
  have hK₂1 : 1 ≤ K₂ := by have := abs_nonneg K₁; rw [hK₂]; linarith
  refine ⟨K₂, ?_⟩
  have hρ : 0 < 1 - β - 2 * ε - σ := by linarith
  have eA : ∀ᶠ x : ℝ in atTop, 2 * K₂ ≤ x ^ (1 - β - 2 * ε - σ) :=
    (tendsto_rpow_atTop hρ).eventually_ge_atTop _
  have eB : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ ε := (tendsto_rpow_atTop hε).eventually_ge_atTop _
  have eC := p210n_logpow1 σ hσ
  filter_upwards [hS ε hε, eA, eB, eC, eventually_ge_atTop Z₀, eventually_ge_atTop X₀,
    eventually_ge_atTop (6 : ℝ), hK₁, (tendsto_rpow_atTop hσ).eventually_ge_atTop 1]
    with x hSx hAx hBx hCx hZx hXx hx6 hK₁x hxσ
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨P₀, hP₀, hP₀c⟩ := p210n_pool_P0 C f σ x
  have hP₀card : x ^ (1 - β - ε) ≤ (P₀.card : ℝ) := by rw [hP₀c]; exact hSx
  obtain ⟨P₁, hP₁sub, hP₁card, g, hg⟩ := hX₀ x hXx P₀
    (fun p hp => ⟨(hP₀ p hp).1, (hP₀ p hp).2.2.1, (hP₀ p hp).2.2.2.1⟩)
  have hP₁big : x ^ (1 - β - 2 * ε) ≤ (P₁.card : ℝ) := by
    have h3 : x ^ (-ε) * x ^ (1 - β - ε) ≤ x ^ (-ε) * (P₀.card : ℝ) :=
      mul_le_mul_of_nonneg_left hP₀card (by positivity)
    have h4 : x ^ (-ε) * x ^ (1 - β - ε) = x ^ (1 - β - 2 * ε) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    linarith
  have hP₁1 : (1 : ℝ) ≤ P₁.card :=
    le_trans (Real.one_le_rpow hx1 (by linarith)) hP₁big
  have hP₁ne : P₁.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (lt_of_lt_of_le one_pos (by exact_mod_cast hP₁1))
  have hel : ∀ p ∈ P₁, p.Prime ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x ∧ C p ∧
      ∀ ℓ ∈ (f p).primeFactors, (ℓ : ℝ) ≤ x ^ σ := fun p hp => hP₀ p (hP₁sub hp)
  have hp3 : ∀ p ∈ P₁, 3 ≤ p := by
    intro p hp
    have := (hel p hp).2.1
    have h' : (3 : ℝ) < p := by linarith
    exact_mod_cast h'.le
  set L : ℕ := P₁.lcm f with hLdef
  have hLlog : Real.log L ≤ K₁ * x ^ σ := hK₁x f P₁ (fun p hp =>
    ⟨hf0 p (hp3 p hp), by
      have h1 : (f p : ℝ) ≤ 2 * (p : ℝ) ^ 4 := by exact_mod_cast hfle p
      have h2 : (p : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) (hel p hp).2.2.1 4
      linarith, (hel p hp).2.2.2.2⟩)
  obtain ⟨p1, hp1⟩ := hP₁ne
  have hLne : L ≠ 0 := by
    intro h
    rw [hLdef, Finset.lcm_eq_zero_iff] at h
    obtain ⟨q, hq, hq0⟩ := h
    have := hf0 q (hp3 q hq)
    omega
  have hfdL : ∀ p ∈ P₁, f p ∣ L := fun p hp => Finset.dvd_lcm hp
  have hL2 : 2 ≤ L := by
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hLne) (hfdL p1 hp1)
    have := hf0 p1 (hp3 p1 hp1)
    omega
  have hcop : Nat.Coprime g L :=
    p210n_coprime_lcm f hfcop P₁ g (fun p hp => ⟨by have := hp3 p hp; omega, hg p hp⟩)
  obtain ⟨p₀, hp₀, hp₀mod, hlo, hhi⟩ := hZ₀ L hL2 g hcop x hZx
  have hL2r : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  obtain ⟨hxp₀, hlogp₀⟩ := p210n_pool_p0 x L p₀ K₁ σ hx6 hxσ hL2r hCx hLlog hlo hhi
  have hp₀3 : 3 ≤ p₀ := by
    have : (3 : ℝ) < p₀ := by linarith
    exact_mod_cast this.le
  have hMge : 2 ≤ f p₀ := hf0 p₀ hp₀3
  have hlogM : Real.log (f p₀ : ℕ) ≤ K₂ * x ^ σ := by
    have h1 : ((f p₀ : ℕ) : ℝ) ≤ 2 * (p₀ : ℝ) ^ 4 := by exact_mod_cast hfle p₀
    have hMpos : (0 : ℝ) < (f p₀ : ℕ) := by exact_mod_cast (by omega : 0 < f p₀)
    have hp0pos : (0 : ℝ) < p₀ := by linarith
    calc Real.log (f p₀ : ℕ) ≤ Real.log (2 * (p₀ : ℝ) ^ 4) := Real.log_le_log hMpos h1
      _ = Real.log 2 + 4 * Real.log p₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ K₂ * x ^ σ := by
          have : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          have h2 : 0 ≤ |K₁| := abs_nonneg K₁
          rw [hK₂]
          nlinarith
  have hlogp₀' : Real.log p₀ ≤ K₂ * x ^ σ := by
    refine hlogp₀.trans ?_
    rw [hK₂]
    have h2 : 0 ≤ |K₁| := abs_nonneg K₁
    nlinarith
  have hmodP : ∀ p ∈ P₁, f p ∣ f p₀ ∧ p₀ ≡ p [MOD f p] := by
    intro p hp
    have h1 : p₀ ≡ g [MOD f p] := Nat.ModEq.of_dvd (hfdL p hp) hp₀mod
    have h2 : p₀ ≡ p [MOD f p] := h1.trans (hg p hp)
    exact ⟨hfmod p₀ p (by have := hp3 p hp; omega) h2, h2⟩
  have hrp : ∀ p ∈ P₁, p % r = c := fun p hp => (hrc p (hel p hp).2.2.2.1).2
  have hp₀r : p₀ % r = c := by
    have h1 : p₀ ≡ p1 [MOD f p1] := (hmodP p1 hp1).2
    have h2 : p₀ ≡ p1 [MOD r] := Nat.ModEq.of_dvd (hrc p1 (hel p1 hp1).2.2.2.1).1 h1
    exact Eq.trans (h2 : p₀ % r = p1 % r) (hrp p1 hp1)
  -- the primes dividing M
  have hMne : f p₀ ≠ 0 := by omega
  have hexp3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have hprune := p210n_prune (f p₀) hMne (Real.exp 1) (by have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith)
    P₁ (fun p hp => ⟨(hel p hp).1, by have := (hel p hp).2.1; linarith⟩)
  rw [Real.log_exp, mul_one] at hprune
  have hcardpr : ((P₁.filter (fun p => p ∣ f p₀)).card : ℝ) ≤ K₂ * x ^ σ := hprune.trans hlogM
  have hsum : ((P₁.filter (fun p => p ∣ f p₀)).card : ℝ) +
      ((P₁.filter (fun p => ¬ p ∣ f p₀)).card : ℝ) = P₁.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := P₁) (fun p => p ∣ f p₀)
  have hKσ : K₂ * x ^ σ ≤ x ^ (1 - β - 2 * ε) / 2 := by
    have h1 : x ^ (1 - β - 2 * ε) = x ^ (1 - β - 2 * ε - σ) * x ^ σ := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    rw [h1]
    have : 0 ≤ x ^ σ := by positivity
    nlinarith
  have hsplit : x ^ (1 - β - 2 * ε) = x ^ (1 - (β + 3 * ε)) * x ^ ε := by
    rw [← Real.rpow_add hxpos]; congr 1; ring
  have hPcard : x ^ (1 - (β + 3 * ε)) ≤ ((P₁.filter (fun p => ¬ p ∣ f p₀)).card : ℝ) := by
    have h0 : 0 ≤ x ^ (1 - (β + 3 * ε)) := by positivity
    nlinarith
  refine ⟨P₁.filter (fun p => ¬ p ∣ f p₀), p₀, hp₀, hxp₀, hlogp₀', hMge, hlogM, hPcard, hp₀r, ?_⟩
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpP, hpnd⟩ := hp
  refine ⟨(hel p hpP).1, (hel p hpP).2.1, (hel p hpP).2.2.1, ?_, (hmodP p hpP).1, (hmodP p hpP).2,
    hrp p hpP⟩
  exact (Nat.Prime.coprime_iff_not_dvd (hel p hpP).1).2 hpnd
