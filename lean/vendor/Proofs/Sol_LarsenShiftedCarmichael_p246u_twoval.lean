/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_twoval`, Prove2Me theorem 5038a035-66c5-54e4-b069-d77913f50256
  https://prove2.me/theorems/5038a035-66c5-54e4-b069-d77913f50256
Submission e524b892-d827-4130-b9d2-160252ee50ae by vincentmele,
  submitted 2026-12-30 02:40 UTC, accepted 2026-12-30 02:46 UTC.
Statement by vincentmele, published 2026-12-30 02:15 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:46 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_twoval`;
  7 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_HughesCSP_Paper_pollack_brun_upper_corrected
import Theorems.Thm_ArtinPrimitiveRoots_mertens_product
import Theorems.Thm_LarsenShiftedCarmichael_p246u_sing
import Theorems.Thm_LarsenShiftedCarmichael_p246u_classes

/-!
# `dk + a` and `d'k + a` both prime, `k/2` rough

Write `k = 2n`. Pollack's upper-bound sieve on `n ≤ x` with the classes `0`, `−a(2d)⁻¹`, `−a(2d')⁻¹` at each prime
`p ≤ z = ⌊x^{ι'}⌋` gives `≪ x / log z · ∏_{p ≤ z} (1 − ν_p/p)`. Here `ν_p = 2` unless `p = 2`, `p ∣ dd'` or `p ∣ d − d'`;
`1 − ν_p/p ≤ (1 − 1/p)² w_p` with `w_2 = 4`, `w_p = 1 + 6/p` for odd `p ∣ dd'`, `w_p = 1 + 1/(p − 2)` for odd `p ∣ d − d'`,
`p ∤ dd'`, and `w_p = 1` otherwise. Mertens' product theorem bounds `∏ (1 − 1/p)² ≪ 1/log² z`, and `p246u_sing` the
product over `p ∣ d − d'` by `O(log log x)`.
-/

namespace P246uTwoval

open Finset

/-- The forbidden classes at `p`. -/
private def Om (d d' : ℕ) (a : ℤ) (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun r => r = 0 ∨ (p : ℤ) ∣ 2 * d * r + a ∨ (p : ℤ) ∣ 2 * d' * r + a)

private def nu (d d' : ℕ) (a : ℤ) (p : ℕ) : ℕ := (Om d d' a p).card - 1

private lemma zero_mem (d d' : ℕ) (a : ℤ) {p : ℕ} (hp : 0 < p) : 0 ∈ Om d d' a p := by
  rw [Om, Finset.mem_filter, Finset.mem_range]; exact ⟨hp, Or.inl rfl⟩

/-- The local factor. -/
private noncomputable def w (d d' : ℕ) (δ p : ℕ) : ℝ :=
  (if p = 2 then 4 else 1) * (if p ≠ 2 ∧ p ∣ d * d' then 1 + 6 / (p : ℝ) else 1) *
    (if p ≠ 2 ∧ ¬ p ∣ d * d' ∧ p ∣ δ then 1 + 1 / ((p : ℝ) - 2) else 1)

private lemma prod_w_le (d d' δ z : ℕ) (hd : d * d' ≠ 0) (hδ : δ ≠ 0) :
    ∏ p ∈ Nat.primesLE z, w d d' δ p ≤
      4 * (∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ))) *
        ∏ p ∈ δ.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
  unfold w
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have b1 : ∏ p ∈ Nat.primesLE z, (if p = 2 then (4 : ℝ) else 1) ≤ 4 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have : ((Nat.primesLE z).filter (fun p => p = 2)).card ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
    calc (4 : ℝ) ^ ((Nat.primesLE z).filter (fun p => p = 2)).card ≤ 4 ^ 1 :=
          pow_le_pow_right₀ (by norm_num) this
      _ = 4 := by norm_num
  have b2 : ∏ p ∈ Nat.primesLE z, (if p ≠ 2 ∧ p ∣ d * d' then 1 + 6 / (p : ℝ) else 1) ≤
      ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) := by
    rw [← Finset.prod_filter]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.2 ⟨(Nat.mem_primesLE.1 hp.1).2, hp.2.2, hd⟩
    · intro p _; positivity
    · intro p _ _; have : 0 ≤ 6 / (p : ℝ) := by positivity
      linarith
  have b3 : ∏ p ∈ Nat.primesLE z,
      (if p ≠ 2 ∧ ¬ p ∣ d * d' ∧ p ∣ δ then 1 + 1 / ((p : ℝ) - 2) else 1) ≤
      ∏ p ∈ δ.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) := by
    rw [← Finset.prod_filter]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hpp := (Nat.mem_primesLE.1 hp.1).2
      refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hp.2.2.2, hδ⟩, ?_⟩
      have := hpp.two_le; have := hp.2.1; omega
    · intro p hp
      have h := Finset.mem_filter.1 hp
      have h22 := (Nat.mem_primesLE.1 h.1).2.two_le
      have h3 : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by have := h.2.1; omega)
      have : 0 ≤ 1 / ((p : ℝ) - 2) := by apply div_nonneg one_pos.le; linarith
      linarith
    · intro p hp _
      have h3 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hp).2
      have : 0 ≤ 1 / ((p : ℝ) - 2) := by apply div_nonneg one_pos.le; linarith
      linarith
  have n2 : 0 ≤ ∏ p ∈ Nat.primesLE z, (if p ≠ 2 ∧ p ∣ d * d' then 1 + 6 / (p : ℝ) else 1) := by
    apply Finset.prod_nonneg; intro p _; split_ifs <;> positivity
  have n3 : 0 ≤ ∏ p ∈ Nat.primesLE z,
      (if p ≠ 2 ∧ ¬ p ∣ d * d' ∧ p ∣ δ then 1 + 1 / ((p : ℝ) - 2) else 1) := by
    apply Finset.prod_nonneg; intro p hp; split_ifs with h
    · have := (Nat.mem_primesLE.1 hp).2.two_le
      have h3 : (2 : ℝ) < p := by have := h.1; exact_mod_cast (by omega : 2 < p)
      have : 0 ≤ 1 / ((p : ℝ) - 2) := by apply div_nonneg one_pos.le; linarith
      linarith
    · norm_num
  have n4 : 0 ≤ ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  calc _ ≤ 4 * (∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ))) *
        ∏ p ∈ Nat.primesLE z, (if p ≠ 2 ∧ ¬ p ∣ d * d' ∧ p ∣ δ then 1 + 1 / ((p : ℝ) - 2) else 1) := by
        apply mul_le_mul_of_nonneg_right _ n3
        exact mul_le_mul b1 b2 n2 (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left b3 (by positivity)

private lemma log_pow_bound {x : ℝ} (hx : 3 ≤ x) :
    (1 + Real.log x) ^ 9 * Real.log x ^ 3 ≤ 2 ^ 9 * 24 ^ 12 * x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hL : Real.log x ≤ 24 * x ^ (1 / 24 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (show (0:ℝ) < 1 / 24 by norm_num)
    have e : x ^ (1 / 24 : ℝ) / (1 / 24) = 24 * x ^ (1 / 24 : ℝ) := by ring
    linarith
  have h12 : Real.log x ^ 12 ≤ 24 ^ 12 * x ^ (1 / 2 : ℝ) := by
    calc Real.log x ^ 12 ≤ (24 * x ^ (1 / 24 : ℝ)) ^ 12 := pow_le_pow_left₀ (by linarith) hL 12
      _ = 24 ^ 12 * x ^ (1 / 2 : ℝ) := by
          have e : (x ^ (1 / 24 : ℝ)) ^ 12 = x ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
          rw [mul_pow, e]
  calc (1 + Real.log x) ^ 9 * Real.log x ^ 3 ≤ (2 * Real.log x) ^ 9 * Real.log x ^ 3 := by
        gcongr; linarith
    _ = 2 ^ 9 * Real.log x ^ 12 := by ring
    _ ≤ 2 ^ 9 * (24 ^ 12 * x ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- If `n % p` is a forbidden class for some `p ≤ z`, then `p ∣ n` or `n ≤ z`. -/
private lemma caught (d d' : ℕ) (hd : 0 < d) (hd' : 0 < d') {a : ℤ} (ha : a = 1 ∨ a = -1) (n z p : ℕ)
    (hn : 1 ≤ n) (hp : p.Prime) (hpz : p ≤ z) (hmem : n % p ∈ Om d d' a p)
    (hpr : (((d * (2 * n) : ℕ) : ℤ) + a).natAbs.Prime) (hpr' : (((d' * (2 * n) : ℕ) : ℤ) + a).natAbs.Prime) :
    p ∣ n ∨ n ≤ z := by
  rw [Om, Finset.mem_filter] at hmem
  have key : ∀ e : ℕ, 0 < e → (p : ℤ) ∣ 2 * e * (n % p : ℕ) + a →
      (((e * (2 * n) : ℕ) : ℤ) + a).natAbs.Prime → n ≤ z := by
    intro e he hdv hprime
    have hmod : (p : ℤ) ∣ 2 * e * (n : ℤ) + a := by
      have h1 : (2 * e * (n : ℤ) + a) - (2 * e * ((n % p : ℕ) : ℤ) + a) = 2 * e * p * (n / p : ℕ) := by
        have := Nat.mod_add_div n p
        have h2 : (n : ℤ) = ((n % p : ℕ) : ℤ) + p * ((n / p : ℕ) : ℤ) := by exact_mod_cast this.symm
        rw [h2]; ring
      have : (p : ℤ) ∣ (2 * e * (n : ℤ) + a) - (2 * e * ((n % p : ℕ) : ℤ) + a) := by
        rw [h1]; exact ⟨2 * e * ((n / p : ℕ) : ℤ), by ring⟩
      have h3 := dvd_add this hdv
      rwa [sub_add_cancel] at h3
    have hcast : (((e * (2 * n) : ℕ) : ℤ) + a) = 2 * e * (n : ℤ) + a := by push_cast; ring
    rw [hcast] at hprime
    have hpos : 0 < 2 * (e : ℤ) * n + a := by
      have : (1 : ℤ) ≤ e := by exact_mod_cast he
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      rcases ha with rfl | rfl <;> nlinarith
    have hdvdabs : p ∣ (2 * (e : ℤ) * n + a).natAbs := by
      have := Int.natAbs_dvd_natAbs.2 hmod
      simpa using this
    have heq := (Nat.prime_dvd_prime_iff_eq hp hprime).1 hdvdabs
    have habs : ((2 * (e : ℤ) * n + a).natAbs : ℤ) = 2 * e * n + a := Int.natAbs_of_nonneg hpos.le
    have hle : 2 * (e : ℤ) * n + a ≤ z := by
      rw [← habs, ← heq]; exact_mod_cast hpz
    have : (1 : ℤ) ≤ e := by exact_mod_cast he
    have : (n : ℤ) ≤ z := by rcases ha with rfl | rfl <;> nlinarith
    exact_mod_cast this
  rcases hmem.2 with h0 | h1 | h2
  · left; exact Nat.dvd_of_mod_eq_zero h0
  · right; exact key d hd (by exact_mod_cast h1) hpr
  · right; exact key d' hd' (by exact_mod_cast h2) hpr'

end P246uTwoval

open P246uTwoval Finset in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_twoval (a : ℤ) (ha : a = 1 ∨ a = -1) (ι : ℝ) (hι : 0 < ι) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d d' : ℕ, 0 < d → 0 < d' → d ≠ d' →
      (d : ℝ) ≤ x → (d' : ℝ) ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
          (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧ (((d' * k : ℕ) : ℤ) + a).natAbs.Prime).card : ℝ) ≤
        C * (∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ))) * Real.log (Real.log x) * x /
          Real.log x ^ 3 := by
  obtain ⟨C₁, Z0, hC₁, hZ0, hP⟩ := HughesCSP.Paper.pollack_brun_upper_corrected 2
  obtain ⟨Cs, hCs, hsing⟩ := LarsenShiftedCarmichael.p246u_sing
  set g := Real.exp (-Real.eulerMascheroniConstant) with hg
  have hgpos : 0 < g := Real.exp_pos _
  have hev : ∀ᶠ y : ℝ in Filter.atTop, ArtinPrimitiveRoots.mertensProduct y * Real.log y < 2 * g :=
    ArtinPrimitiveRoots.mertens_product.eventually (gt_mem_nhds (by linarith))
  obtain ⟨y₁, hy₁⟩ := Filter.eventually_atTop.1 hev
  set ι' := min ι (1 / 4) with hι'
  have hι'pos : 0 < ι' := lt_min hι (by norm_num)
  have hι'le : ι' ≤ ι := min_le_left _ _
  have hι'4 : ι' ≤ 1 / 4 := min_le_right _ _
  set c := ι' / 2 with hc
  have hcpos : 0 < c := by positivity
  set CM := 16 * C₁ * g ^ 2 * (1 + Cs) / c ^ 3 with hCM
  set CE := (C₁ + 1) * 2 ^ 9 * 24 ^ 12 with hCE
  refine ⟨CM + CE, by positivity,
    max (Real.exp (Real.exp 1)) ((2 * (Z0 + |y₁| + 4)) ^ (1 / ι')), fun x hx d d' hd hd' hdd hdx hd'x => ?_⟩
  have hxe : Real.exp (Real.exp 1) ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlx : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxe; rwa [Real.log_exp] at this
  have hL1 : 1 < Real.log x := lt_of_lt_of_le (by have := Real.add_one_le_exp (1:ℝ); linarith) hlx
  have hLL1 : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlx; rwa [Real.log_exp] at this
  have hx3 : 3 ≤ x := by
    have := Real.add_one_le_exp (Real.exp 1)
    have := Real.exp_one_gt_d9; linarith
  have hx1 : 1 ≤ x := by linarith
  -- the sifting level
  set u := x ^ ι' with hu
  have hupos : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hubig : 2 * (Z0 + |y₁| + 4) ≤ u := by
    have := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hx) hι'pos.le
    rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hι'pos.ne', Real.rpow_one] at this
  set z : ℕ := ⌊u⌋₊ with hz
  have hz_le : (z : ℝ) ≤ u := Nat.floor_le hupos.le
  have hz_gt : u < z + 1 := Nat.lt_floor_add_one _
  have hz_ge : u / 2 ≤ z := by have := abs_nonneg y₁; linarith
  have hzZ : Z0 ≤ (z : ℝ) := by have := abs_nonneg y₁; linarith
  have hzy : y₁ ≤ (z : ℝ) := by have := le_abs_self y₁; linarith
  have hz4 : (4 : ℝ) ≤ z := by have := abs_nonneg y₁; linarith
  have hlogu : Real.log u = ι' * Real.log x := Real.log_rpow hx0 _
  have hlogz : c * Real.log x ≤ Real.log z := by
    have h1 : Real.log (u / 2) ≤ Real.log z := Real.log_le_log (by positivity) hz_ge
    rw [Real.log_div hupos.ne' (by norm_num), hlogu] at h1
    have h2 : Real.log 2 ≤ c * Real.log x := by
      have hu4 : 4 ≤ u := by have := abs_nonneg y₁; linarith
      have : Real.log 4 ≤ Real.log u := Real.log_le_log (by norm_num) hu4
      rw [hlogu] at this
      have e : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [hc]; linarith
    rw [hc] at h2 ⊢; linarith
  have hlcpos : 0 < c * Real.log x := by positivity
  have hlz : 0 < Real.log z := lt_of_lt_of_le hlcpos hlogz
  have hwx : u ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (show ι' ≤ 1 by linarith); rwa [Real.rpow_one] at this
  have hzx : (z : ℝ) ≤ x := le_trans hz_le hwx
  have hz2sq : (z : ℝ) ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
    have h1 : u ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    calc (z : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hz_le 2
      _ ≤ _ := h1
  -- Pollack's sieve
  have hrange : ∀ p ∈ Nat.primesLE z, 0 ∈ Om d d' a p ∧ Om d d' a p ⊆ Finset.range p ∧ nu d d' a p < p ∧
      nu d d' a p ≤ 2 ∧ nu d d' a p + 1 ≤ (Om d d' a p).card ∧ (Om d d' a p).card ≤ 2 + 1 := by
    intro p hp
    have hpp := (Nat.mem_primesLE.1 hp).2
    have h0 := zero_mem d d' a hpp.pos
    have hsub : Om d d' a p ⊆ Finset.range p := Finset.filter_subset _ _
    have hc3 : (Om d d' a p).card ≤ 3 := (LarsenShiftedCarmichael.p246u_classes d d' hdd a ha p hpp).1
    have hcp : (Om d d' a p).card ≤ p := by simpa using Finset.card_le_card hsub
    have hc1 : 1 ≤ (Om d d' a p).card := Finset.card_pos.2 ⟨0, h0⟩
    refine ⟨h0, hsub, ?_, ?_, ?_, by omega⟩ <;> unfold nu <;> omega
  have hpol := hP z hzZ 0 ⌊x⌋₊ (nu d d' a) (Om d d' a) hrange
  rw [show 3 * (2 + 1) = 9 by rfl] at hpol
  set T' := (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => ∀ p ∈ Nat.primesLE z, n % p ∉ Om d d' a p) with hT'
  -- the counted set injects into `T' ∪ [1, z]` by `k ↦ k/2`
  set T := (Finset.Icc 1 ⌊x⌋₊).filter fun k => Even k ∧ x ^ ι < ((k / 2).minFac : ℝ) ∧
      (((d * k : ℕ) : ℤ) + a).natAbs.Prime ∧ (((d' * k : ℕ) : ℤ) + a).natAbs.Prime with hT
  have himg : T.image (fun k => k / 2) ⊆ T' ∪ Finset.Icc 1 z := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkx⟩, hev2, hmin, hpr, hpr'⟩ := hk
    have hk2 : k = 2 * (k / 2) := (Nat.two_mul_div_two_of_even hev2).symm
    have hn1 : 1 ≤ k / 2 := by omega
    rw [hk2] at hpr hpr'
    rw [Finset.mem_union, hT', Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    by_cases hall : ∀ p ∈ Nat.primesLE z, (k / 2) % p ∉ Om d d' a p
    · left; exact ⟨⟨by omega, by omega⟩, hall⟩
    · right
      push Not at hall
      obtain ⟨p, hp, hmem⟩ := hall
      have hpp := Nat.mem_primesLE.1 hp
      rcases caught d d' hd hd' ha (k / 2) z p hn1 hpp.2 hpp.1 hmem hpr hpr' with h | h
      · exfalso
        have hmin' : (k / 2).minFac ≤ p := Nat.minFac_le_of_dvd hpp.2.two_le h
        have hpz : (p : ℝ) ≤ z := by exact_mod_cast hpp.1
        have hwι : u ≤ x ^ ι := Real.rpow_le_rpow_of_exponent_le hx1 hι'le
        have : ((k / 2).minFac : ℝ) ≤ p := by exact_mod_cast hmin'
        linarith
      · exact ⟨hn1, h⟩
  have hinj : Set.InjOn (fun k => k / 2) (T : Set ℕ) := by
    intro k hk k' hk' he
    simp only at he
    rw [Finset.mem_coe, hT, Finset.mem_filter] at hk hk'
    have h1 := Nat.two_mul_div_two_of_even hk.2.1
    have h2 := Nat.two_mul_div_two_of_even hk'.2.1
    omega
  have hcardT : (T.card : ℝ) ≤ T'.card + z := by
    have h1 : T.card = (T.image (fun k => k / 2)).card := (Finset.card_image_of_injOn hinj).symm
    have h2 := Finset.card_le_card himg
    have h3 := Finset.card_union_le T' (Finset.Icc 1 z)
    rw [Nat.card_Icc] at h3
    have : T.card ≤ T'.card + z := by omega
    exact_mod_cast this
  -- the main term
  set δ := ((d : ℤ) - d').natAbs with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ]; intro h; apply hdd; have := Int.natAbs_eq_zero.1 h; omega
  have hdd0 : d * d' ≠ 0 := by positivity
  set Pd := ∏ p ∈ (d * d').primeFactors, (1 + 6 / (p : ℝ)) with hPd
  have hPd1 : 1 ≤ Pd := Finset.one_le_prod fun p _ => by
    have : 0 ≤ 6 / (p : ℝ) := by positivity
    linarith
  set S := ∏ p ∈ δ.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2)) with hSdef
  have hS : S ≤ (1 + Cs) * Real.log (Real.log x) := by
    by_cases h3 : 3 ≤ δ
    · have h1 := hsing δ h3
      have hδx : (δ : ℝ) ≤ x := by
        have : (δ : ℤ) ≤ max d d' := by rw [hδ]; omega
        have : (δ : ℝ) ≤ max (d : ℝ) d' := by
          have h' : ((δ : ℤ) : ℝ) ≤ ((max d d' : ℕ) : ℤ) := by exact_mod_cast this
          push_cast at h'; exact_mod_cast h'
        exact le_trans this (max_le hdx hd'x)
      have h2 : Real.log (Real.log δ) ≤ Real.log (Real.log x) := by
        have hδ3 : (3 : ℝ) ≤ δ := by exact_mod_cast h3
        apply Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hδx)
      calc S ≤ Cs * Real.log (Real.log δ) := h1
        _ ≤ Cs * Real.log (Real.log x) := mul_le_mul_of_nonneg_left h2 hCs.le
        _ ≤ (1 + Cs) * Real.log (Real.log x) := by linarith only [hLL1]
    · have : S = 1 := by
        rw [hSdef]
        apply Finset.prod_eq_one
        intro p hp
        exfalso
        rw [Finset.mem_filter] at hp
        have := Nat.le_of_mem_primeFactors hp.1
        omega
      rw [this]
      have : 0 ≤ Cs * Real.log (Real.log x) := by positivity
      linarith only [this, hLL1]
  have hS1 : 1 ≤ S := Finset.one_le_prod fun p hp => by
    have h3 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hp).2
    have : 0 ≤ 1 / ((p : ℝ) - 2) := by apply div_nonneg one_pos.le; linarith
    linarith
  have hprodmu : ∏ p ∈ Nat.primesLE z, (1 - (nu d d' a p : ℝ) / p) ≤
      (∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ))) ^ 2 * (4 * Pd * S) := by
    have h1 : ∏ p ∈ Nat.primesLE z, (1 - (nu d d' a p : ℝ) / p) ≤
        ∏ p ∈ Nat.primesLE z, ((1 - 1 / (p : ℝ)) ^ 2 * w d d' δ p) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpp := (Nat.mem_primesLE.1 hp).2
        have hc3 : (Om d d' a p).card ≤ 3 := (LarsenShiftedCarmichael.p246u_classes d d' hdd a ha p hpp).1
        have hcp : (Om d d' a p).card ≤ p := by
          have := Finset.card_le_card (show Om d d' a p ⊆ Finset.range p from Finset.filter_subset _ _)
          simpa using this
        have : (nu d d' a p : ℝ) ≤ p := by unfold nu; exact_mod_cast (by omega : (Om d d' a p).card - 1 ≤ p)
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        rw [sub_nonneg, div_le_one hp0]; exact this
      · intro p hp; exact (LarsenShiftedCarmichael.p246u_classes d d' hdd a ha p (Nat.mem_primesLE.1 hp).2).2
    rw [Finset.prod_mul_distrib, Finset.prod_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (prod_w_le d d' δ z hdd0 hδ0) (by positivity))
  have hmert : ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) ≤ 2 * g / Real.log z := by
    have h1 := hy₁ z hzy
    have e : ArtinPrimitiveRoots.mertensProduct (z : ℝ) = ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) := by
      unfold ArtinPrimitiveRoots.mertensProduct; rw [Nat.floor_natCast]; rfl
    rw [e] at h1
    rw [le_div_iff₀ hlz]; linarith
  have hprodnn : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg; intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hnunn : 0 ≤ ∏ p ∈ Nat.primesLE z, (1 - (nu d d' a p : ℝ) / p) := by
    apply Finset.prod_nonneg; intro p hp
    have hpp := (Nat.mem_primesLE.1 hp).2
    have hc3 : (Om d d' a p).card ≤ 3 := (LarsenShiftedCarmichael.p246u_classes d d' hdd a ha p hpp).1
    have hcp : (Om d d' a p).card ≤ p := by
      have := Finset.card_le_card (show Om d d' a p ⊆ Finset.range p from Finset.filter_subset _ _)
      simpa using this
    have : (nu d d' a p : ℝ) ≤ p := by unfold nu; exact_mod_cast (by omega : (Om d d' a p).card - 1 ≤ p)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [sub_nonneg, div_le_one hp0]; exact this
  have hB : (((⌊x⌋₊ - 0 : ℕ)) : ℝ) ≤ x := by simpa using Nat.floor_le hx0.le
  have hmain : C₁ * ((((⌊x⌋₊ - 0 : ℕ)) : ℝ) / Real.log z *
      ∏ p ∈ Nat.primesLE z, (1 - (nu d d' a p : ℝ) / p)) ≤
      CM * Pd * Real.log (Real.log x) * x / Real.log x ^ 3 := by
    have h1 : ∏ p ∈ Nat.primesLE z, (1 - (nu d d' a p : ℝ) / p) ≤
        (2 * g / Real.log z) ^ 2 * (4 * Pd * ((1 + Cs) * Real.log (Real.log x))) := by
      refine hprodmu.trans ?_
      apply mul_le_mul (pow_le_pow_left₀ hprodnn hmert 2) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : (((⌊x⌋₊ - 0 : ℕ)) : ℝ) / Real.log z * ∏ p ∈ Nat.primesLE z, (1 - (nu d d' a p : ℝ) / p) ≤
        x / Real.log z * ((2 * g / Real.log z) ^ 2 * (4 * Pd * ((1 + Cs) * Real.log (Real.log x)))) :=
      mul_le_mul (div_le_div_of_nonneg_right hB hlz.le) h1 hnunn (by positivity)
    have h3 : x / Real.log z * ((2 * g / Real.log z) ^ 2 * (4 * Pd * ((1 + Cs) * Real.log (Real.log x)))) =
        16 * g ^ 2 * (1 + Cs) * Pd * Real.log (Real.log x) * x / Real.log z ^ 3 := by
      field_simp; ring
    have h4 : 16 * g ^ 2 * (1 + Cs) * Pd * Real.log (Real.log x) * x / Real.log z ^ 3 ≤
        16 * g ^ 2 * (1 + Cs) * Pd * Real.log (Real.log x) * x / (c * Real.log x) ^ 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hlcpos.le hlogz 3
    have h5 : C₁ * (16 * g ^ 2 * (1 + Cs) * Pd * Real.log (Real.log x) * x / (c * Real.log x) ^ 3) =
        CM * Pd * Real.log (Real.log x) * x / Real.log x ^ 3 := by
      rw [hCM]; field_simp
    calc _ ≤ C₁ * (x / Real.log z * ((2 * g / Real.log z) ^ 2 *
          (4 * Pd * ((1 + Cs) * Real.log (Real.log x))))) := mul_le_mul_of_nonneg_left h2 hC₁.le
      _ = C₁ * (16 * g ^ 2 * (1 + Cs) * Pd * Real.log (Real.log x) * x / Real.log z ^ 3) := by rw [h3]
      _ ≤ C₁ * (16 * g ^ 2 * (1 + Cs) * Pd * Real.log (Real.log x) * x / (c * Real.log x) ^ 3) :=
          mul_le_mul_of_nonneg_left h4 hC₁.le
      _ = _ := h5
  -- the error term
  have hE : C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ 9 + z ≤ CE * Pd * Real.log (Real.log x) * x / Real.log x ^ 3 := by
    have hlzx : Real.log z ≤ Real.log x := Real.log_le_log (by linarith) hzx
    have h1 : (1 + Real.log z) ^ 9 ≤ (1 + Real.log x) ^ 9 := by gcongr
    have hb := log_pow_bound hx3
    have hsq0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hxx : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
    have hz1 : (z : ℝ) ≤ (z : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    have hone : (1 : ℝ) ≤ (1 + Real.log x) ^ 9 := one_le_pow₀ (by linarith)
    have hE1 : C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ 9 + z ≤ (C₁ + 1) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9 := by
      have : (z : ℝ) ^ 2 * (1 + Real.log z) ^ 9 ≤ x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9 :=
        mul_le_mul hz2sq h1 (by positivity) hsq0
      have hB2 : (z : ℝ) ≤ x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9 := by
        calc (z : ℝ) ≤ (z : ℝ) ^ 2 := hz1
          _ ≤ x ^ (1 / 2 : ℝ) := hz2sq
          _ = x ^ (1 / 2 : ℝ) * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hone hsq0
      have hA' : C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ 9 ≤ C₁ * (x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hC₁.le
      calc C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ 9 + z
          ≤ C₁ * (x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9) + x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9 :=
            add_le_add hA' hB2
        _ = (C₁ + 1) * x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9 := by ring
    have hE2 : x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9 ≤ 2 ^ 9 * 24 ^ 12 * x / Real.log x ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9 * Real.log x ^ 3
          = x ^ (1 / 2 : ℝ) * ((1 + Real.log x) ^ 9 * Real.log x ^ 3) := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * (2 ^ 9 * 24 ^ 12 * x ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hb hsq0
        _ = 2 ^ 9 * 24 ^ 12 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hxx]
    have hE3 : CE * x / Real.log x ^ 3 ≤ CE * Pd * Real.log (Real.log x) * x / Real.log x ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hPL : 1 ≤ Pd * Real.log (Real.log x) := one_le_mul_of_one_le_of_one_le hPd1 hLL1
      calc CE * x = (CE * x) * 1 := by ring
        _ ≤ (CE * x) * (Pd * Real.log (Real.log x)) := mul_le_mul_of_nonneg_left hPL (by positivity)
        _ = CE * Pd * Real.log (Real.log x) * x := by ring
    calc _ ≤ _ := hE1
      _ = (C₁ + 1) * (x ^ (1 / 2 : ℝ) * (1 + Real.log x) ^ 9) := by ring
      _ ≤ (C₁ + 1) * (2 ^ 9 * 24 ^ 12 * x / Real.log x ^ 3) := mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = CE * x / Real.log x ^ 3 := by rw [hCE]; ring
      _ ≤ _ := hE3
  calc (T.card : ℝ) ≤ T'.card + z := hcardT
    _ ≤ C₁ * ((((⌊x⌋₊ - 0 : ℕ)) : ℝ) / Real.log z * ∏ p ∈ Nat.primesLE z, (1 - (nu d d' a p : ℝ) / p)) +
        C₁ * (z : ℝ) ^ 2 * (1 + Real.log z) ^ 9 + z := by linarith [hpol]
    _ ≤ CM * Pd * Real.log (Real.log x) * x / Real.log x ^ 3 +
        CE * Pd * Real.log (Real.log x) * x / Real.log x ^ 3 := by linarith [hmain, hE]
    _ = (CM + CE) * Pd * Real.log (Real.log x) * x / Real.log x ^ 3 := by ring
