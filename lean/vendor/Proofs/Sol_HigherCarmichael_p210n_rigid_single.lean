/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.p210n_rigid_single`, Prove2Me theorem 441cb9d0-29cf-5e0d-a2d8-05de24f4fe79
  https://prove2.me/theorems/441cb9d0-29cf-5e0d-a2d8-05de24f4fe79
Submission db16fee2-ac01-4604-850e-92d098c72ea9 by vincentmele,
  submitted 2026-12-24 17:33 UTC, accepted 2026-12-24 17:34 UTC.
Statement by vincentmele, published 2026-12-24 17:23 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:34 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_p210n_rigid_single`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_HigherCarmichael_howe_construction
import Theorems.Thm_HigherCarmichael_p210n_subset_count
import Theorems.Thm_ACarmichael_lcm_smooth_bound
import Theorems.Thm_ACarmichael_primeCounting_le
open Real Filter
open scoped Topology

namespace HigherCarmichael

private theorem p210n_lcm_log_d (d : ℕ) (hd : 1 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    ∃ K₁ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ (f : ℕ → ℕ) (P : Finset ℕ),
      (∀ p ∈ P, 2 ≤ f p ∧ (f p : ℝ) ≤ x ^ d ∧ ∀ q ∈ (f p).primeFactors, (q : ℝ) ≤ x ^ σ) →
      Real.log (P.lcm f : ℕ) ≤ K₁ * x ^ σ := by
  obtain ⟨C₀, hC₀, hπ⟩ := ACarmichael.primeCounting_le
  refine ⟨C₀ * d / σ, ?_⟩
  filter_upwards [(tendsto_rpow_atTop hσ).eventually_ge_atTop 2, eventually_ge_atTop (2 : ℝ)]
    with x hxσ hx2 f P hP
  have hxpos : 0 < x := by linarith
  have hy0 : 0 ≤ x ^ σ := by positivity
  have hB : 1 ≤ x ^ d := one_le_pow₀ (by linarith)
  have h := ACarmichael.lcm_smooth_bound P f (x ^ σ) (x ^ d) hy0 hB
    (fun s hs => ⟨by have := (hP s hs).1; omega, (hP s hs).2.1, (hP s hs).2.2⟩)
  refine h.trans ?_
  have hπ' := hπ (x ^ σ) hxσ
  have hlogy : Real.log (x ^ σ) = σ * Real.log x := Real.log_rpow hxpos σ
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : Real.log (x ^ d) = d * Real.log x := by rw [Real.log_pow]
  have hl2pos : 0 ≤ Real.log (x ^ d) := Real.log_nonneg hB
  calc (Nat.primeCounting ⌊x ^ σ⌋₊ : ℝ) * Real.log (x ^ d)
      ≤ (C₀ * x ^ σ / Real.log (x ^ σ)) * (d * Real.log x) :=
        mul_le_mul hπ' (le_of_eq hl2) hl2pos (by rw [hlogy]; positivity)
    _ = C₀ * d / σ * x ^ σ := by rw [hlogy]; field_simp

private theorem p210n_howe_pos (m p : ℕ) (hp : 2 ≤ p) : ∀ r ∈ Finset.Icc 1 m, 0 < p ^ r - 1 := by
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
  have : p ^ 1 ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr1
  have h2 : p ^ 1 = p := pow_one p
  omega

private theorem p210n_howe_le (m p : ℕ) (x : ℝ) (hp : 2 ≤ p) (hpx : (p : ℝ) ≤ x) :
    (howeModulus m p : ℝ) ≤ x ^ (m * m) := by
  have h1 : howeModulus m p ∣ ∏ r ∈ Finset.Icc 1 m, (p ^ r - 1) := Finset.lcm_dvd_prod _ _
  have hpos : 0 < ∏ r ∈ Finset.Icc 1 m, (p ^ r - 1) :=
    Finset.prod_pos (p210n_howe_pos m p hp)
  have h2 : howeModulus m p ≤ ∏ r ∈ Finset.Icc 1 m, (p ^ r - 1) := Nat.le_of_dvd hpos h1
  have h3 : ∏ r ∈ Finset.Icc 1 m, (p ^ r - 1) ≤ (p ^ m) ^ (Finset.Icc 1 m).card := by
    apply Finset.prod_le_pow_card
    intro r hr
    have hr' := Finset.mem_Icc.1 hr
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) hr'.2)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h3
  have h4 : (howeModulus m p : ℝ) ≤ ((p : ℝ) ^ m) ^ m := by exact_mod_cast h2.trans h3
  refine h4.trans ?_
  rw [← pow_mul]
  exact pow_le_pow_left₀ (by positivity) hpx _

private theorem p210n_howe_ge (m p : ℕ) (hm : 1 ≤ m) (hp : 3 ≤ p) : 2 ≤ howeModulus m p := by
  have hdvd : p ^ 1 - 1 ∣ howeModulus m p :=
    Finset.dvd_lcm (s := Finset.Icc 1 m) (f := fun r => p ^ r - 1) (Finset.mem_Icc.2 ⟨le_rfl, hm⟩)
  have hne : howeModulus m p ≠ 0 := by
    unfold howeModulus
    intro h
    rw [Finset.lcm_eq_zero_iff] at h
    obtain ⟨r, hr, hq0⟩ := h
    have := p210n_howe_pos m p (by omega) r hr
    omega
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  have h2 : p ^ 1 = p := pow_one p
  omega

private theorem p210n_prime_dvd_lcm (f : ℕ → ℕ) (P : Finset ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (h : ℓ ∣ P.lcm f) : ∃ p ∈ P, ℓ ∣ f p := by
  have h1 : ℓ ∣ ∏ p ∈ P, f p := h.trans (Finset.lcm_dvd_prod P f)
  exact (Prime.dvd_finsetProd_iff hℓ.prime f).1 h1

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

private theorem p210n_rigid_arith (m L : ℕ) (hm : 1 ≤ m) (B : Finset ℕ) (hL : 1 ≤ L)
    (hB : ∀ p ∈ B, p.Prime ∧ ¬ p ∣ L ∧ ∀ r : ℕ, 1 ≤ r → r ≤ m → (p ^ r - 1) ∣ L)
    (hprod : ∏ q ∈ B, q ≡ 1 [MOD L]) (hcard : 2 ≤ B.card) :
    IsRigidCarmichael m (∏ q ∈ B, q) ∧ (∏ q ∈ B, q).primeFactors = B := by
  have hpr : ∀ p ∈ B, p.Prime := fun p hp => (hB p hp).1
  have hpf : (∏ q ∈ B, q).primeFactors = B := Nat.primeFactors_prod hpr
  have hsq : Squarefree (∏ q ∈ B, q) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_)
      (fun q hq => (hpr q hq).squarefree)
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hpr a ha) (hpr b hb)).2 hab
  have hn1 : 1 < ∏ q ∈ B, q := by
    obtain ⟨a, ha⟩ : B.Nonempty := Finset.card_pos.1 (by omega)
    have h1 : a ∣ ∏ q ∈ B, q := Finset.dvd_prod_of_mem _ ha
    have h2 : 0 < ∏ q ∈ B, q := Finset.prod_pos (fun q hq => (hpr q hq).pos)
    exact lt_of_lt_of_le (hpr a ha).one_lt (Nat.le_of_dvd h2 h1)
  have hnp : ¬ (∏ q ∈ B, q).Prime := by
    intro h
    have := Nat.Prime.primeFactors h
    rw [hpf] at this
    rw [this] at hcard
    simp at hcard
  refine ⟨howe_construction m L _ hm hL ⟨hsq, hn1, hprod, ?_⟩ hnp, hpf⟩
  intro p hp
  rw [hpf] at hp
  exact ⟨(hB p hp).1, (hB p hp).2.1, fun r h1 h2 => (hB p hp).2.2 r h1 h2⟩

end HigherCarmichael

open HigherCarmichael

theorem _root_.P2MRelease.sol_HigherCarmichael_p210n_rigid_single (hGRH : ABCarmichael.GRHStatement) (m : ℕ) (hm : 1 ≤ m)
    (σ β ε : ℝ) (hσ : 0 < σ) (hβ : 0 ≤ β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (h1 : σ + β + ε < 1 / 2) (h2 : σ + 3 * β + 6 * ε < 1)
    (hS : SupplyOrder m σ β) :
    ∀ᶠ x : ℝ in atTop, ∃ k : ℕ, x ^ (σ + 2 * (β + ε) + 2 * ε) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ x ^ (σ + 2 * (β + ε) + 2 * ε) + 1 ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, IsRigidCarmichael m n ∧ (n : ℝ) ≤ x ^ ((1 + ε) * k)) ∧
        x ^ ((1 - σ - 3 * (β + ε) - 5 * ε) * k) ≤ (F.card : ℝ) := by
  obtain ⟨K₁, hK₁⟩ := p210n_lcm_log_d (m * m) (Nat.one_le_iff_ne_zero.2 (by positivity)) σ hσ
  have hSC := p210n_subset_count hGRH σ (β + ε) ε K₁ hσ (by linarith) hε (by linarith)
    (by linarith) (by linarith)
  have hS' := hS ε hε
  have ea : ∀ᶠ x : ℝ in atTop, 4 ≤ x ^ (σ + 2 * (β + ε) + 2 * ε) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have eb : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (1 - σ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  filter_upwards [hS', hK₁, hSC, ea, eb, eventually_ge_atTop (6 : ℝ),
    (tendsto_rpow_atTop hσ).eventually_ge_atTop 1] with x hSx hK hSCx hax hbx hx3 hxσ
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨P₀, hP₀, hP₀c⟩ := p210n_pool_P0 (fun _ => True) (howeModulus m) σ x
  have hP₀card : x ^ (1 - β - ε) ≤ (P₀.card : ℝ) := by rw [hP₀c]; exact hSx
  have hp3 : ∀ p ∈ P₀, 3 ≤ p := by
    intro p hp
    have := (hP₀ p hp).2.1
    have h' : (3 : ℝ) < p := by linarith
    exact_mod_cast h'.le
  set L : ℕ := P₀.lcm (howeModulus m) with hLdef
  have hLlog : Real.log L ≤ K₁ * x ^ σ := hK _ P₀ (fun p hp =>
    ⟨p210n_howe_ge m p hm (hp3 p hp), p210n_howe_le m p x (by have := hp3 p hp; omega)
      (hP₀ p hp).2.2.1, (hP₀ p hp).2.2.2.2⟩)
  have hP₀1 : (1 : ℝ) ≤ P₀.card := le_trans (Real.one_le_rpow hx1 (by linarith)) hP₀card
  have hP₀ne : P₀.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (lt_of_lt_of_le one_pos (by exact_mod_cast hP₀1))
  obtain ⟨p1, hp1⟩ := hP₀ne
  have hLne : L ≠ 0 := by
    intro h
    rw [hLdef, Finset.lcm_eq_zero_iff] at h
    obtain ⟨q, hq, hq0⟩ := h
    have := p210n_howe_ge m q hm (hp3 q hq)
    omega
  have hLdvd : ∀ p ∈ P₀, howeModulus m p ∣ L := fun p hp => Finset.dvd_lcm hp
  have hL2 : 2 ≤ L := by
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hLne) (hLdvd p1 hp1)
    have := p210n_howe_ge m p1 hm (hp3 p1 hp1)
    omega
  have hL2r : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hndvd : ∀ p ∈ P₀, ¬ p ∣ L := by
    intro p hp hpL
    obtain ⟨q, hq, hpq⟩ := p210n_prime_dvd_lcm (howeModulus m) P₀ p (hP₀ p hp).1 (hpL)
    have hle : (p : ℝ) ≤ x ^ σ := (hP₀ q hq).2.2.2.2 p (Nat.mem_primeFactors.2
      ⟨(hP₀ p hp).1, hpq, by have := p210n_howe_ge m q hm (hp3 q hq); omega⟩)
    have h3 : x = x ^ σ * x ^ (1 - σ) := by rw [← Real.rpow_add hxpos]; simp
    have h4 := (hP₀ p hp).2.1
    have hxs : 0 < x ^ σ := by positivity
    nlinarith
  have hlogL : Real.log (L : ℕ) ≤ K₁ * x ^ σ := hLlog
  obtain ⟨k, hk1, hk2, F, hF, hFc⟩ := hSCx L hL2 hlogL P₀
    (fun p hp => ⟨(hP₀ p hp).1, (hP₀ p hp).2.1, (hP₀ p hp).2.2.1,
      (Nat.Prime.coprime_iff_not_dvd (hP₀ p hp).1).2 (hndvd p hp)⟩)
    (by rw [show 1 - (β + ε) = 1 - β - ε by ring]; exact hP₀card)
  have hBel : ∀ B ∈ F, B ⊆ P₀ ∧ ∏ p ∈ B, p ≡ 1 [MOD L] ∧ (1 - ε) * k ≤ (B.card : ℝ) ∧
      (B.card : ℝ) ≤ (1 + ε) * k := hF
  have hB2 : ∀ B ∈ F, 2 ≤ B.card := by
    intro B hB
    have := (hBel B hB).2.2.1
    have h' : (2 : ℝ) ≤ B.card := by nlinarith
    exact_mod_cast h'
  have hdvdr : ∀ p ∈ P₀, ∀ r : ℕ, 1 ≤ r → r ≤ m → (p ^ r - 1) ∣ L := by
    intro p hp r h1 h2
    have : p ^ r - 1 ∣ howeModulus m p :=
      Finset.dvd_lcm (s := Finset.Icc 1 m) (f := fun r => p ^ r - 1) (Finset.mem_Icc.2 ⟨h1, h2⟩)
    exact this.trans (hLdvd p hp)
  have harith : ∀ B ∈ F, IsRigidCarmichael m (∏ q ∈ B, q) ∧ (∏ q ∈ B, q).primeFactors = B := by
    intro B hB
    exact p210n_rigid_arith m L hm B (by omega)
      (fun p hp => ⟨(hP₀ p ((hBel B hB).1 hp)).1, hndvd p ((hBel B hB).1 hp),
        hdvdr p ((hBel B hB).1 hp)⟩) (hBel B hB).2.1 (hB2 B hB)
  have hinj : Set.InjOn (fun B : Finset ℕ => ∏ q ∈ B, q) (F : Set (Finset ℕ)) := by
    intro B₁ h₁ B₂ h₂ he
    have e1 := (harith B₁ h₁).2
    have e2 := (harith B₂ h₂).2
    rw [← e1, ← e2]
    exact congrArg Nat.primeFactors he
  refine ⟨k, hk1, hk2, F.image (fun B => ∏ q ∈ B, q), ?_, ?_⟩
  · intro n hn
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hn
    refine ⟨(harith B hB).1, ?_⟩
    obtain ⟨hBP, _, _, hhigh⟩ := hBel B hB
    have hprodle : ((∏ q ∈ B, q : ℕ) : ℝ) ≤ x ^ (B.card : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => (hP₀ q (hBP hq)).2.2.1)
    exact hprodle.trans (Real.rpow_le_rpow_of_exponent_le hx1 hhigh)
  · rw [Finset.card_image_of_injOn hinj]
    exact hFc
