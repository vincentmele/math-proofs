/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186v_transfer`, Prove2Me theorem 54fc7fdd-e584-5dc0-9770-d5bba098363c
  https://prove2.me/theorems/54fc7fdd-e584-5dc0-9770-d5bba098363c
Submission 1c3d4a52-2592-4a36-acf0-89e777d85f14 by vincentmele,
  submitted 2026-12-23 09:03 UTC, accepted 2026-12-23 09:05 UTC.
Statement by vincentmele, published 2026-12-23 09:02 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 09:05 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186v_transfer`;
  54 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
-- Adapted from platform submission 7968753e (ArtinPrimitiveRoots.bombieri_vinogradov_of_psi); helper lemmas copied and renamed.
import Mathlib
import Definitions.Def_ArtinBV
import Definitions.Def_ArtinSieve

section

end

section
/-!
# Discrete partial summation and bounds for character sums
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Finset

end ABCarmichael.P186V.transfer
end

section
/-!
# Elementary divisor-sum estimates
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Finset

private theorem conv_sum {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) (X : ℕ) :
    ∑ n ∈ Ioc 0 X, ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2 =
      ∑ a ∈ Ioc 0 X, ∑ b ∈ Ioc 0 (X / a), F a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2.1, p.2.2⟩) (fun p _ => ⟨p.1 * p.2, (p.1, p.2)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n, a, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hn0, hnX⟩, hab, -⟩ := h
    subst hab
    have ha : 0 < a := Nat.pos_of_mul_pos_right hn0
    have hb : 0 < b := Nat.pos_of_mul_pos_left hn0
    refine ⟨⟨ha, le_trans (Nat.le_mul_of_pos_right a hb) hnX⟩, hb, ?_⟩
    rw [Nat.le_div_iff_mul_le ha]
    linarith [mul_comm a b]
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨ha, haX⟩, hb, hbX⟩ := h
    rw [Nat.le_div_iff_mul_le ha] at hbX
    refine ⟨⟨Nat.mul_pos ha hb, by linarith [mul_comm a b]⟩, trivial, by positivity⟩
  · rintro ⟨n, a, b⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨-, hab, -⟩ := h
    subst hab
    rfl
  · rintro ⟨a, b⟩ _
    rfl

/-- The harmonic sum over `(0, X]`. -/
private theorem harm_le (X : ℕ) : ∑ i ∈ Ioc 0 X, (1 / (i : ℝ)) ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have : Icc 1 X = Ioc 0 X := by ext i; simp; omega
  rw [this] at h
  simpa [one_div] using h

private theorem harm_nonneg (X : ℕ) : 0 ≤ ∑ i ∈ Ioc 0 X, (1 / (i : ℝ)) :=
  Finset.sum_nonneg fun i _ => by positivity

/-- `n ≤ φ(n) d(n)`. -/
private theorem le_totient_mul_card_divisors (n : ℕ) (hn : n ≠ 0) :
    n ≤ n.totient * n.divisors.card := by
  rw [Nat.totient_eq_prod_factorization hn, Nat.card_divisors hn, Finsupp.prod,
    Nat.support_factorization, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p :=
    (Nat.Prime.factorization_pos_of_dvd hpp hn (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨k, hk⟩ : ∃ k, n.factorization p = k + 1 := ⟨n.factorization p - 1, by omega⟩
  rw [hk]
  have hp2 := hpp.two_le
  simp only [Nat.add_sub_cancel, pow_succ]
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have : p ≤ (p - 1) * 2 := by omega
  calc p ≤ (p - 1) * 2 := this
    _ ≤ (p - 1) * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)

/-- `∑_{m ≤ Q} 1/φ(m) ≤ (1 + log Q)^2`. -/
private theorem sum_inv_totient_le (Q : ℕ) :
    ∑ m ∈ Ioc 0 Q, (1 / (m.totient : ℝ)) ≤ (1 + Real.log Q) ^ 2 := by
  have h1 : ∀ m ∈ Ioc 0 Q, (1 / (m.totient : ℝ)) ≤
      ∑ x ∈ m.divisorsAntidiagonal, (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm0 : m ≠ 0 := hm.1.ne'
    have hcard : (m.divisorsAntidiagonal).card = m.divisors.card := by
      rw [← Nat.map_div_right_divisors, Finset.card_map]
    have hval : ∀ x ∈ m.divisorsAntidiagonal, (1 / (x.1 : ℝ)) * (1 / (x.2 : ℝ)) = 1 / m := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      rw [one_div_mul_one_div, ← Nat.cast_mul, hx.1]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul]
    have ht : 0 < m.totient := Nat.totient_pos.mpr hm.1
    have key := le_totient_mul_card_divisors m hm0
    have key' : (m : ℝ) ≤ m.totient * m.divisors.card := by exact_mod_cast key
    rw [div_le_iff₀ (by exact_mod_cast ht)]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm.1
    calc (1 : ℝ) = m * (1 / m) := by field_simp
      _ ≤ (m.totient * m.divisors.card) * (1 / m) :=
          mul_le_mul_of_nonneg_right key' (by positivity)
      _ = ↑(m.divisors.card) * (1 / ↑m) * ↑m.totient := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [conv_sum (fun a b => (1 / (a : ℝ)) * (1 / (b : ℝ))) Q]
  calc ∑ a ∈ Ioc 0 Q, ∑ b ∈ Ioc 0 (Q / a), (1 / (a : ℝ)) * (1 / (b : ℝ))
      ≤ ∑ a ∈ Ioc 0 Q, ∑ b ∈ Ioc 0 Q, (1 / (a : ℝ)) * (1 / (b : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ioc_subset_Ioc_right (Nat.div_le_self _ _)) (fun _ _ _ => by positivity)
    _ = (∑ i ∈ Ioc 0 Q, (1 / (i : ℝ))) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    _ ≤ (1 + Real.log Q) ^ 2 := pow_le_pow_left₀ (harm_nonneg Q) (harm_le Q) 2

end ABCarmichael.P186V.transfer
end

section
/-!
# Vaughan's identity and the resulting decomposition of `ψ(X, χ)`
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

end ABCarmichael.P186V.transfer
end

section
/-!
# Type I bounds in Vaughan's decomposition
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

private theorem log_le_of_mem {X n : ℕ} (hn : n ∈ Ioc 0 X) : Real.log n ≤ Real.log X := by
  rw [Finset.mem_Ioc] at hn
  exact Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)

end ABCarmichael.P186V.transfer
end

section
/-!
# Comparing `Li` with `∑ 1/log j`
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Finset Real

private theorem antitoneOn_inv_log : AntitoneOn (fun t : ℝ => 1 / Real.log t) (Set.Ici 2) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have h1 : 0 < Real.log a := Real.log_pos (by linarith)
  have h2 : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  exact one_div_le_one_div_of_le h1 h2

private theorem li_sum_compare (k : ℕ) (hk : 2 ≤ k) :
    |ArtinPrimitiveRoots.logIntegral k - ∑ j ∈ Ioc 1 k, 1 / Real.log j| ≤ 1 / Real.log 2 := by
  set f : ℝ → ℝ := fun t => 1 / Real.log t with hf
  set a := k - 2 with ha
  have hk' : (k : ℝ) = 2 + a := by rw [ha]; push_cast [hk]; ring
  have hanti : AntitoneOn f (Set.Icc 2 (2 + a)) :=
    antitoneOn_inv_log.mono (fun t ht => ht.1)
  have hI1 := hanti.integral_le_sum
  have hI2 := hanti.sum_le_integral
  have hli : ArtinPrimitiveRoots.logIntegral k = ∫ x in (2 : ℝ)..2 + a, f x := by
    rw [ArtinPrimitiveRoots.logIntegral, hk']
  have hsum : ∑ j ∈ Ioc 1 k, 1 / Real.log j = ∑ i ∈ range (a + 1), f (2 + i) := by
    rw [show k = 1 + (a + 1) by omega, ← Finset.Ico_add_one_add_one_eq_Ioc,
      Finset.sum_Ico_eq_sum_range]
    rw [show 1 + (a + 1) + 1 - (1 + 1) = a + 1 by omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]; push_cast; ring_nf
  have hs1 : ∑ i ∈ range (a + 1), f (2 + i) = ∑ i ∈ range a, f (2 + i) + f (2 + a) :=
    Finset.sum_range_succ _ _
  have hs2 : ∑ i ∈ range (a + 1), f (2 + i) = ∑ i ∈ range a, f (2 + (i + 1 : ℕ)) + f 2 := by
    rw [Finset.sum_range_succ']; simp
  have hfa : 0 ≤ f (2 + a) := by
    simp only [hf]; exact one_div_nonneg.mpr (Real.log_nonneg (by have : (0:ℝ) ≤ a := Nat.cast_nonneg a; linarith))
  have hf2 : f 2 = 1 / Real.log 2 := rfl
  rw [hli, hsum, abs_le]
  constructor
  · rw [hs2]; linarith
  · rw [hs1]; linarith

end ABCarmichael.P186V.transfer
end

section
/-!
# From `θ(k; q, a)` to `π(Y; q, a) - Li(Y)/φ(q)` by partial summation
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Finset Real

/-- Real Abel summation. -/
private theorem abel_sum_real (g f : ℕ → ℝ) (s N : ℕ) (hsN : s ≤ N) :
    ∑ k ∈ Ioc s N, g k * f k =
      (∑ j ∈ Ioc s N, g j) * f N - ∑ k ∈ Ico s N, (∑ j ∈ Ioc s k, g j) * (f (k + 1) - f k) := by
  induction N, hsN using Nat.le_induction with
  | base => simp
  | succ N hsN ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ico_succ_top hsN]
    ring

/-- `θ(k; q, a)`. -/
private noncomputable def thetaq (k q a : ℕ) : ℝ :=
  ∑ j ∈ Ioc 1 k, (if j.Prime ∧ j ≡ a [MOD q] then Real.log j else 0)

/-- The error `G_q(k) = θ(k; q, a) - (k - 1)/φ(q)`. -/
private noncomputable def Gq (k q a : ℕ) : ℝ :=
  ∑ j ∈ Ioc 1 k, ((if j.Prime ∧ j ≡ a [MOD q] then Real.log j else 0) - 1 / q.totient)

private theorem pi_eq_sum (Y : ℝ) (q a : ℕ) :
    (ArtinPrimitiveRoots.primeCountingAP Y q a : ℝ) =
      ∑ j ∈ Ioc 1 ⌊Y⌋₊, (if j.Prime ∧ j ≡ a [MOD q] then (1 : ℝ) else 0) := by
  rw [ArtinPrimitiveRoots.primeCountingAP, Finset.sum_boole]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, hp, hpa⟩; exact ⟨⟨hp.one_lt, by omega⟩, hp, hpa⟩
  · rintro ⟨⟨_, h⟩, hp, hpa⟩; exact ⟨by omega, hp, hpa⟩

private theorem li_sub_li_floor (Y : ℝ) (hY : 2 ≤ Y) :
    |ArtinPrimitiveRoots.logIntegral Y - ArtinPrimitiveRoots.logIntegral ⌊Y⌋₊| ≤ 1 / Real.log 2 := by
  set N := ⌊Y⌋₊ with hN
  have hN2 : (2 : ℝ) ≤ N := by
    have : 2 ≤ N := Nat.le_floor (by exact_mod_cast hY)
    exact_mod_cast this
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hYN : Y - N < 1 := by have := Nat.lt_floor_add_one Y; linarith
  have hcont : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b →
      IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have : 2 ≤ t := by
      rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.1]
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos (by linarith)).ne').continuousWithinAt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hcont 2 N le_rfl hN2)
    (hcont N Y hN2 hY)
  rw [ArtinPrimitiveRoots.logIntegral, ArtinPrimitiveRoots.logIntegral, ← hsplit, add_sub_cancel_left]
  have hb : ∀ t ∈ Set.uIoc (N : ℝ) Y, ‖1 / Real.log t‖ ≤ 1 / Real.log 2 := by
    intro t ht
    rw [Set.uIoc_of_le hNY] at ht
    have h2t : 2 ≤ t := by linarith [ht.1]
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (Real.log_nonneg (by linarith)))]
    exact one_div_le_one_div_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) h2t)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Y - N)] at this
  have h2 : 0 < 1 / Real.log 2 := by have := Real.log_two_gt_d9; positivity
  nlinarith

/-- The per-modulus partial summation estimate. -/
private theorem abs_pi_sub_li_le (Y : ℝ) (hY : 2 ≤ Y) (q a : ℕ) (hq : 1 ≤ q) :
    |(ArtinPrimitiveRoots.primeCountingAP Y q a : ℝ) - ArtinPrimitiveRoots.logIntegral Y / q.totient|
      ≤ |Gq ⌊Y⌋₊ q a| * (1 / Real.log ⌊Y⌋₊) +
        ∑ k ∈ Ico 2 ⌊Y⌋₊, |Gq k q a| * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) + 3 := by
  set N := ⌊Y⌋₊ with hN
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hY)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set f : ℕ → ℝ := fun k => 1 / Real.log k with hf
  set g : ℕ → ℝ := fun j => (if j.Prime ∧ j ≡ a [MOD q] then Real.log j else 0) - 1 / q.totient
    with hg
  -- the identity
  have hpi : (ArtinPrimitiveRoots.primeCountingAP Y q a : ℝ) =
      ∑ k ∈ Ioc 1 N, g k * f k + (1 / (q.totient : ℝ)) * ∑ k ∈ Ioc 1 N, f k := by
    rw [pi_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ioc] at hj
    have hl : Real.log j ≠ 0 := (Real.log_pos (by exact_mod_cast hj.1)).ne'
    simp only [hg, hf]
    split_ifs <;> field_simp <;> ring
  have hG : ∀ k, Gq k q a = ∑ j ∈ Ioc 1 k, g j := fun k => rfl
  have habel := abel_sum_real g f 1 N (by omega)
  -- the `k = 1` term vanishes
  have hIco : ∑ k ∈ Ico 1 N, (∑ j ∈ Ioc 1 k, g j) * (f (k + 1) - f k) =
      ∑ k ∈ Ico 2 N, (∑ j ∈ Ioc 1 k, g j) * (f (k + 1) - f k) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N)]
    simp
  rw [hIco] at habel
  have hfN : 0 ≤ f N := one_div_nonneg.mpr (Real.log_natCast_nonneg N)
  have hmono : ∀ k ∈ Ico 2 N, 0 ≤ f k - f (k + 1) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    simp only [hf]
    have h1 : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk.1)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk0 : (0 : ℝ) < k := by linarith
    have h2 : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk0 (by push_cast; linarith)
    have := one_div_le_one_div_of_le h1 h2
    linarith
  have hmain : |∑ k ∈ Ioc 1 N, g k * f k| ≤ |Gq N q a| * f N +
      ∑ k ∈ Ico 2 N, |Gq k q a| * (f k - f (k + 1)) := by
    rw [habel, ← hG]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hfN]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
      rw [abs_mul, ← hG, abs_sub_comm, abs_of_nonneg (hmono k hk)]
  have hli1 := li_sum_compare N hN2
  have hli2 := li_sub_li_floor Y hY
  rw [← hN] at hli2
  have hl2 : 1 / Real.log 2 < 1.45 := by
    have := Real.log_two_gt_d9
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hφ1 : 1 / (q.totient : ℝ) ≤ 1 := by
    rw [div_le_one hφ]; exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hrest : |(1 / (q.totient : ℝ)) * ∑ k ∈ Ioc 1 N, f k -
      ArtinPrimitiveRoots.logIntegral Y / q.totient| ≤ 3 := by
    have e : (1 / (q.totient : ℝ)) * ∑ k ∈ Ioc 1 N, f k -
        ArtinPrimitiveRoots.logIntegral Y / q.totient =
        (1 / (q.totient : ℝ)) * ((∑ k ∈ Ioc 1 N, f k - ArtinPrimitiveRoots.logIntegral N) +
          (ArtinPrimitiveRoots.logIntegral N - ArtinPrimitiveRoots.logIntegral Y)) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |∑ k ∈ Ioc 1 N, f k - ArtinPrimitiveRoots.logIntegral N| ≤ 1 / Real.log 2 := by
      rw [abs_sub_comm]; exact hli1
    have h2 : |ArtinPrimitiveRoots.logIntegral N - ArtinPrimitiveRoots.logIntegral Y| ≤
        1 / Real.log 2 := by rw [abs_sub_comm]; exact hli2
    have h3 := abs_add_le (∑ k ∈ Ioc 1 N, f k - ArtinPrimitiveRoots.logIntegral N)
      (ArtinPrimitiveRoots.logIntegral N - ArtinPrimitiveRoots.logIntegral Y)
    have h4 : 0 ≤ |∑ k ∈ Ioc 1 N, f k - ArtinPrimitiveRoots.logIntegral N +
        (ArtinPrimitiveRoots.logIntegral N - ArtinPrimitiveRoots.logIntegral Y)| := abs_nonneg _
    calc 1 / (q.totient : ℝ) * |∑ k ∈ Ioc 1 N, f k - ArtinPrimitiveRoots.logIntegral N +
          (ArtinPrimitiveRoots.logIntegral N - ArtinPrimitiveRoots.logIntegral Y)|
        ≤ 1 * |∑ k ∈ Ioc 1 N, f k - ArtinPrimitiveRoots.logIntegral N +
          (ArtinPrimitiveRoots.logIntegral N - ArtinPrimitiveRoots.logIntegral Y)| :=
          mul_le_mul_of_nonneg_right hφ1 h4
      _ ≤ 3 := by linarith
  rw [hpi, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  have e2 : ∀ k ∈ Ico 2 N, |Gq k q a| * (f k - f (k + 1)) =
      |Gq k q a| * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := fun k _ => rfl
  rw [← Finset.sum_congr rfl e2]
  linarith

end ABCarmichael.P186V.transfer
end

section
/-!
# Summing the partial-summation estimate over moduli
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

private theorem sum_pi_le (Y : ℝ) (hY : 2 ≤ Y) (T : Finset ℕ) (hT : ∀ q ∈ T, 1 ≤ q) (v : ℕ → ℕ)
    (B : ℝ) (hB : ∀ k, 2 ≤ k → k ≤ ⌊Y⌋₊ → ∑ q ∈ T, |Gq k q (v q)| ≤ B) :
    ∑ q ∈ T, |(ArtinPrimitiveRoots.primeCountingAP Y q (v q) : ℝ) -
        ArtinPrimitiveRoots.logIntegral Y / q.totient| ≤ B * (1 / Real.log 2) + 3 * T.card := by
  set N := ⌊Y⌋₊ with hN
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hY)
  set f : ℕ → ℝ := fun k => 1 / Real.log k with hf
  have hpt := fun q hq => abs_pi_sub_li_le Y hY q (v q) (hT q hq)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul]
  have hmono : ∀ k ∈ Ico 2 N, 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
    have h1 : 0 < Real.log k := Real.log_pos (by linarith)
    have h2 : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have := one_div_le_one_div_of_le h1 h2
    linarith
  have h1 : (∑ q ∈ T, |Gq N q (v q)|) * (1 / Real.log N) ≤ B * (1 / Real.log N) :=
    mul_le_mul_of_nonneg_right (hB N hN2 le_rfl) (one_div_nonneg.mpr (Real.log_natCast_nonneg N))
  have h2 : ∑ k ∈ Ico 2 N, ∑ q ∈ T, |Gq k q (v q)| * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))
      ≤ ∑ k ∈ Ico 2 N, B * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_mul]
    have hk := Finset.mem_Ico.mp hk
    exact mul_le_mul_of_nonneg_right (hB k hk.1 hk.2.le) (hmono k (Finset.mem_Ico.mpr hk))
  have htel : ∑ k ∈ Ico 2 N, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      1 / Real.log 2 - 1 / Real.log N := by
    have := Finset.sum_Ico_sub (fun k : ℕ => -(1 / Real.log k)) (show 2 ≤ N from hN2)
    have e : ∀ k ∈ Ico 2 N, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
        -(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log k) := fun k _ => by ring
    rw [Finset.sum_congr rfl e, this]
    push_cast; ring
  rw [← Finset.mul_sum, htel] at h2
  have h3 : ∑ q ∈ T, (3 : ℝ) = 3 * T.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [h3]
  nlinarith

/-- Number of `n ≤ k` in a residue class. -/
private theorem card_modEq_le (k q a : ℕ) (_hq : 1 ≤ q) :
    ((Ioc 0 k).filter (fun n => n ≡ a [MOD q])).card ≤ k / q + 1 := by
  have hinj : Set.InjOn (fun n => n / q) ↑((Ioc 0 k).filter (fun n => n ≡ a [MOD q])) := by
    intro n hn n' hn' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hn hn'
    simp only at h
    have e1 : n % q = n' % q := hn.2.trans hn'.2.symm
    rw [← Nat.div_add_mod n q, ← Nat.div_add_mod n' q, h, e1]
  have := Finset.card_le_card_of_injOn (fun n => n / q) (t := range (k / q + 1)) ?_ hinj
  · simpa using this
  · intro n hn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioc] at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)

private theorem psiAP_le (k q a : ℕ) (hq : 1 ≤ q) :
    psiAP k q a ≤ ((k : ℝ) / q + 1) * Real.log k := by
  rw [psiAP]
  calc ∑ n ∈ (Ioc 0 k).filter (fun n => n ≡ a [MOD q]), Λ n
      ≤ ∑ n ∈ (Ioc 0 k).filter (fun n => n ≡ a [MOD q]), Real.log k := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_filter] at hn
        exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_of_mem hn.1)
    _ = ((Ioc 0 k).filter (fun n => n ≡ a [MOD q])).card * Real.log k := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) / q + 1) * Real.log k := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg k)
        have h1 := card_modEq_le k q a hq
        have h2 : ((k / q : ℕ) : ℝ) ≤ (k : ℝ) / q := Nat.cast_div_le
        have h3 : (((Ioc 0 k).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤ ((k / q : ℕ) : ℝ) + 1 := by
          exact_mod_cast h1
        linarith

private theorem psiAP_nonneg (k q a : ℕ) : 0 ≤ psiAP k q a :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

/-- `|θ(k;q,a) - ψ(k;q,a)| ≤ 2 √k log k`. -/
private theorem abs_thetaq_sub_psiAP_le (k q a : ℕ) (hk : 1 ≤ k) :
    |thetaq k q a - psiAP k q a| ≤ 2 * √(k : ℝ) * Real.log k := by
  set F : ℕ → ℝ := fun n => if n.Prime ∧ n ≡ a [MOD q] then Λ n else 0 with hF
  have e1 : thetaq k q a = ∑ n ∈ Ioc 0 k, F n := by
    rw [← Finset.sum_Ioc_consecutive F (Nat.zero_le 1) hk]
    have h0 : ∑ n ∈ Ioc 0 1, F n = 0 := by simp [hF, Nat.not_prime_one]
    rw [h0, zero_add, thetaq]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [hF]
    split_ifs with h
    · rw [ArithmeticFunction.vonMangoldt_apply_prime h.1]
    · rfl
  have e2 : psiAP k q a = ∑ n ∈ Ioc 0 k, (if n ≡ a [MOD q] then Λ n else 0) := by
    rw [psiAP, Finset.sum_filter]
  have hdiff : psiAP k q a - thetaq k q a =
      ∑ n ∈ Ioc 0 k, ((if n ≡ a [MOD q] then Λ n else 0) - F n) := by
    rw [e1, e2, Finset.sum_sub_distrib]
  have hlo : 0 ≤ psiAP k q a - thetaq k q a := by
    rw [hdiff]
    refine Finset.sum_nonneg fun n _ => ?_
    simp only [hF]
    split_ifs <;> simp_all [ArithmeticFunction.vonMangoldt_nonneg]
  have hhi : psiAP k q a - thetaq k q a ≤ ∑ n ∈ (Ioc 0 k).filter (fun n => ¬ n.Prime), Λ n := by
    rw [hdiff, Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    simp only [hF]
    split_ifs <;> simp_all [ArithmeticFunction.vonMangoldt_nonneg]
  have hcheb := Chebyshev.psi_sub_theta_eq_sum_not_prime (k : ℝ)
  rw [Nat.floor_natCast] at hcheb
  have hle := Chebyshev.psi_sub_theta_le (x := (k : ℝ)) (by exact_mod_cast hk)
  rw [abs_sub_comm, abs_of_nonneg hlo]
  linarith

end ABCarmichael.P186V.transfer
end

section
/-!
# Elementary asymptotic inequalities
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Real

/-- Powers of `2 + log x` are dominated by any power of `x`. -/
private theorem polylog_le (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ a ≤ C * x ^ ε := by
  set δ := ε / (a + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨(2 + 1 / δ) ^ a, by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ0.le
  have hlog : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0 hδ0
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : 2 + Real.log x ≤ (2 + 1 / δ) * x ^ δ := by
    have : x ^ δ / δ = 1 / δ * x ^ δ := by ring
    nlinarith
  calc (2 + Real.log x) ^ a ≤ ((2 + 1 / δ) * x ^ δ) ^ a :=
        Real.rpow_le_rpow (by positivity) h1 ha
    _ = (2 + 1 / δ) ^ a * x ^ (δ * a) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0]
    _ ≤ (2 + 1 / δ) ^ a * x ^ ε := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by positivity)
        rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

private theorem log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

private theorem log_pos_of_two_le {x : ℝ} (hx : 2 ≤ x) : 0.69 < Real.log x := by
  have h : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have := log_two_gt
  linarith

end ABCarmichael.P186V.transfer
end

section
/-!
# The per-`k` bound for `∑_q |G_q(k)|`
-/

namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots

open Finset Real

private theorem Gq_eq (k q a : ℕ) (hk : 1 ≤ k) :
    Gq k q a = thetaq k q a - ((k : ℝ) - 1) / q.totient := by
  rw [Gq, thetaq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  push_cast [hk]; ring

/-- `|G_q(k)| ≤ |ψ(k;q,a) - k/φ(q)| + 2√k log k + 1`. -/
private theorem abs_Gq_le (k q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    |Gq k q a| ≤ |psiAP k q a - k / q.totient| + (2 * √(k : ℝ) * Real.log k + 1) := by
  rw [Gq_eq k q a hk]
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have h1 := abs_thetaq_sub_psiAP_le k q a hk
  have e : thetaq k q a - ((k : ℝ) - 1) / q.totient =
      (thetaq k q a - psiAP k q a) + (psiAP k q a - k / q.totient) + 1 / q.totient := by ring
  rw [e]
  have h2 : |1 / (q.totient : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; exact hφ
  calc |thetaq k q a - psiAP k q a + (psiAP k q a - k / q.totient) + 1 / q.totient|
      ≤ |thetaq k q a - psiAP k q a| + |psiAP k q a - k / q.totient| + |1 / (q.totient : ℝ)| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- Trivial bound for `∑_q |ψ(k;q,a) - k/φ(q)|` over `q ≤ Q`. -/
private theorem sum_psiAP_trivial (k Q : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 Q) (v : ℕ → ℕ) :
    ∑ q ∈ T, |psiAP k q (v q) - k / q.totient| ≤
      Real.log k * (k * (1 + Real.log Q) + Q) + k * (1 + Real.log Q) ^ 2 := by
  have hpt : ∀ q ∈ T, |psiAP k q (v q) - k / q.totient| ≤
      Real.log k * (k * (1 / (q : ℝ)) + 1) + k * (1 / (q.totient : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hT hq)).1
    have h1 := psiAP_le k q (v q) hq1
    have h0 := psiAP_nonneg k q (v q)
    have h3 : (0 : ℝ) ≤ k / q.totient := by positivity
    rw [abs_le]
    constructor
    · have : (k : ℝ) / q.totient = k * (1 / q.totient) := by ring
      have : 0 ≤ Real.log k * (k * (1 / (q : ℝ)) + 1) := by
        have := Real.log_natCast_nonneg k; positivity
      linarith
    · have e : ((k : ℝ) / q + 1) * Real.log k = Real.log k * (k * (1 / (q : ℝ)) + 1) := by ring
      have : 0 ≤ (k : ℝ) * (1 / (q.totient : ℝ)) := by positivity
      linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hIcc : Icc 1 Q = Ioc 0 Q := by ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc] at hT
  have hS1 : ∑ q ∈ T, (1 / (q : ℝ)) ≤ 1 + Real.log Q :=
    (Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans (harm_le Q)
  have hS2 : ∑ q ∈ T, (1 / (q.totient : ℝ)) ≤ (1 + Real.log Q) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans
      (sum_inv_totient_le Q)
  have hcard : (T.card : ℝ) ≤ Q := by
    have := Finset.card_le_card hT
    rw [Nat.card_Ioc] at this
    exact_mod_cast (by omega : T.card ≤ Q)
  have hlk := Real.log_natCast_nonneg k
  have hk0 : (0 : ℝ) ≤ k := by positivity
  gcongr

end ABCarmichael.P186V.transfer

section
namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots Finset Real
open scoped ArithmeticFunction.vonMangoldt

private theorem card_Ioc_modEq_le (m n q a : ℕ) :
    ((Ioc m n).filter (fun i => i ≡ a [MOD q])).card ≤ (n - m) / q + 1 := by
  have hinj : Set.InjOn (fun i => (i - m - 1) / q) ↑((Ioc m n).filter (fun i => i ≡ a [MOD q])) := by
    intro i hi i' hi' h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hi hi'
    simp only at h
    have e1 : i ≡ i' [MOD q] := hi.2.trans hi'.2.symm
    have e2 : (i - m - 1) + (m + 1) ≡ (i' - m - 1) + (m + 1) [MOD q] := by
      rw [show (i - m - 1) + (m + 1) = i by omega, show (i' - m - 1) + (m + 1) = i' by omega]
      exact e1
    have e3 := Nat.ModEq.add_right_cancel' (m + 1) e2
    have : i - m - 1 = i' - m - 1 := by
      rw [← Nat.div_add_mod (i - m - 1) q, ← Nat.div_add_mod (i' - m - 1) q, h]
      exact congrArg _ e3
    omega
  have := Finset.card_le_card_of_injOn (fun i => (i - m - 1) / q) (t := range ((n - m) / q + 1)) ?_ hinj
  · simpa using this
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hi
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

private theorem Gq_zero_of_le_one (k q a : ℕ) (hk : k ≤ 1) : Gq k q a = 0 := by
  unfold Gq
  rw [Finset.Ioc_eq_empty_of_le hk]; simp

/-- Increment of `G_q` over a short interval. -/
private theorem abs_Gq_sub_le (m n q a : ℕ) (hq : 1 ≤ q) (hmn : m ≤ n) :
    |Gq n q a - Gq m q a| ≤
      Real.log n * (((n - m : ℕ) : ℝ) / q + 1) + ((n - m : ℕ) : ℝ) / q.totient := by
  set u : ℕ → ℝ := fun j => if j.Prime ∧ j ≡ a [MOD q] then Real.log j else 0 with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j => by
    simp only [hu]; split_ifs
    · exact Real.log_natCast_nonneg j
    · exact le_refl _
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsub : Ioc 1 m ⊆ Ioc 1 n := Finset.Ioc_subset_Ioc_right hmn
  set S := Ioc 1 n \ Ioc 1 m with hS
  have hSsub : S ⊆ Ioc m n := by
    intro j hj
    rw [hS, Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc] at hj
    rw [Finset.mem_Ioc]; omega
  have hdiff : Gq n q a - Gq m q a = ∑ j ∈ S, (u j - 1 / (q.totient : ℝ)) := by
    have := Finset.sum_sdiff (f := fun j => u j - 1 / (q.totient : ℝ)) hsub
    simp only [Gq, hu]
    simp only [hu] at this
    linarith
  rw [hdiff, Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ S, u j ≤ Real.log n * (((n - m : ℕ) : ℝ) / q + 1) := by
    calc ∑ j ∈ S, u j ≤ ∑ j ∈ Ioc m n, u j :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun j _ _ => hu0 j)
      _ ≤ ∑ j ∈ Ioc m n, (if j ≡ a [MOD q] then Real.log n else 0) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [hu]
          by_cases hja : j ≡ a [MOD q]
          · rw [if_pos hja]
            split_ifs
            · have hj' := Finset.mem_Ioc.mp hj
              exact Real.log_le_log (by exact_mod_cast (by omega : 0 < j)) (by exact_mod_cast hj'.2)
            · exact Real.log_natCast_nonneg n
          · rw [if_neg hja]
            split_ifs with h2
            · exact absurd h2.2 hja
            · exact le_refl _
      _ = ((Ioc m n).filter (fun j => j ≡ a [MOD q])).card * Real.log n := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((n - m : ℕ) : ℝ) / q + 1) * Real.log n := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg n)
          have c1 := card_Ioc_modEq_le m n q a
          have c2 : (((n - m) / q : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) / q := Nat.cast_div_le
          have c3 : (((Ioc m n).filter (fun j => j ≡ a [MOD q])).card : ℝ) ≤ (((n - m) / q : ℕ) : ℝ) + 1 := by
            exact_mod_cast c1
          linarith
      _ = _ := by ring
  have h2 : ∑ j ∈ S, (1 / (q.totient : ℝ)) ≤ ((n - m : ℕ) : ℝ) / q.totient := by
    calc ∑ j ∈ S, (1 / (q.totient : ℝ)) ≤ ∑ j ∈ Ioc m n, (1 / (q.totient : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun j _ _ => by positivity)
      _ = ((n - m : ℕ) : ℝ) / q.totient := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
  have h3 : 0 ≤ ∑ j ∈ S, u j := Finset.sum_nonneg fun j _ => hu0 j
  have h4 : 0 ≤ ∑ j ∈ S, (1 / (q.totient : ℝ)) := Finset.sum_nonneg fun j _ => by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The middle terms of the partial summation, summed over `q`. -/
private theorem mid_sum (N : ℕ) (hN2 : 2 ≤ N) (T : Finset ℕ) (v : ℕ → ℕ) (M : ℝ)
    (hM : ∀ k, 2 ≤ k → k ≤ N → ∑ q ∈ T, |Gq k q (v q)| ≤ M) :
    ∑ q ∈ T, ∑ k ∈ Ico 2 N, |Gq k q (v q)| * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))
      ≤ M * (1 / Real.log 2) := by
  have hmono : ∀ k ∈ Ico 2 N, 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
    have h1 : 0 < Real.log k := Real.log_pos (by linarith)
    have h2 : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have := one_div_le_one_div_of_le h1 h2
    linarith
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun q _ => abs_nonneg _).trans (hM 2 le_rfl hN2)
  rw [Finset.sum_comm]
  have h2 : ∑ k ∈ Ico 2 N, ∑ q ∈ T, |Gq k q (v q)| * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ))
      ≤ ∑ k ∈ Ico 2 N, M * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_mul]
    have hk' := Finset.mem_Ico.mp hk
    exact mul_le_mul_of_nonneg_right (hM k hk'.1 hk'.2.le) (hmono k hk)
  have htel : ∑ k ∈ Ico 2 N, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
      1 / Real.log 2 - 1 / Real.log N := by
    have := Finset.sum_Ico_sub (fun k : ℕ => -(1 / Real.log k)) (show 2 ≤ N from hN2)
    have e : ∀ k ∈ Ico 2 N, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) =
        -(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log k) := fun k _ => by ring
    rw [Finset.sum_congr rfl e, this]
    push_cast; ring
  rw [← Finset.mul_sum, htel] at h2
  have h3 : 0 ≤ 1 / Real.log (N : ℝ) := one_div_nonneg.mpr (Real.log_natCast_nonneg N)
  refine h2.trans ?_
  nlinarith

/-- Grid points: `∑_q |G_q(s ⌊w_q/s⌋)| ≤ (N/s + 1) M`. -/
private theorem grid_sum (T : Finset ℕ) (w v : ℕ → ℕ) (N s : ℕ) (hw : ∀ q, w q ≤ N) (M : ℝ)
    (hM : ∀ k, k ≤ N → ∑ q ∈ T, |Gq k q (v q)| ≤ M) :
    ∑ q ∈ T, |Gq (s * (w q / s)) q (v q)| ≤ (((N / s : ℕ) : ℝ) + 1) * M := by
  have hpt : ∀ q ∈ T, |Gq (s * (w q / s)) q (v q)| ≤
      ∑ i ∈ range (N / s + 1), |Gq (s * i) q (v q)| := by
    intro q _
    exact Finset.single_le_sum (f := fun i => |Gq (s * i) q (v q)|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hw q))))
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  calc ∑ i ∈ range (N / s + 1), ∑ q ∈ T, |Gq (s * i) q (v q)|
      ≤ ∑ i ∈ range (N / s + 1), M := by
        refine Finset.sum_le_sum fun i hi => hM _ ?_
        have hi' : i ≤ N / s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc s * i ≤ s * (N / s) := Nat.mul_le_mul_left s hi'
          _ ≤ N := Nat.mul_div_le N s
    _ = (((N / s : ℕ) : ℝ) + 1) * M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end ABCarmichael.P186V.transfer
end

section
namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots Finset Real
open scoped ArithmeticFunction.vonMangoldt

/-- Master estimate: partial summation, a grid of step `s`, and a uniform bound `M`. -/
private theorem master (x : ℝ) (hx : 2 ≤ x) (Q s : ℕ) (hs : 1 ≤ s) (y : ℕ → ℝ) (j : ℕ → ℕ)
    (hy : ∀ q, 2 ≤ y q ∧ y q ≤ x) (M : ℝ)
    (hM : ∀ k, 2 ≤ k → k ≤ ⌊x⌋₊ → ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤ M) :
    ∑ q ∈ Icc 1 Q, |(primeCountingAP (y q) q (j q) : ℝ) - logIntegral (y q) / q.totient| ≤
      2 * ((((⌊x⌋₊ / s : ℕ) : ℝ) + 2) * M + Real.log x * (s * (1 + Real.log Q) + Q)
        + s * (1 + Real.log Q) ^ 2) + 3 * Q := by
  have hx0 : 0 < x := by linarith
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun q _ => abs_nonneg _).trans (hM 2 le_rfl hN2)
  have hMall : ∀ k, k ≤ ⌊x⌋₊ → ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤ M := by
    intro k hk
    by_cases hk2 : 2 ≤ k
    · exact hM k hk2 hk
    · have : ∀ q ∈ Icc 1 Q, |Gq k q (j q)| = 0 := fun q _ => by
        rw [Gq_zero_of_le_one k q _ (by omega)]; simp
      rw [Finset.sum_eq_zero this]; exact hM0
  have hNq2 : ∀ q, 2 ≤ ⌊y q⌋₊ := fun q => Nat.le_floor (by exact_mod_cast (hy q).1)
  have hNqN : ∀ q, ⌊y q⌋₊ ≤ ⌊x⌋₊ := fun q => Nat.floor_le_floor (hy q).2
  have hlogNq : ∀ q, Real.log (⌊y q⌋₊ : ℝ) ≤ Real.log x := fun q => by
    have h1 : (⌊y q⌋₊ : ℝ) ≤ x := (Nat.floor_le (by linarith [(hy q).1])).trans (hy q).2
    exact Real.log_le_log (by exact_mod_cast (by have := hNq2 q; omega : 0 < ⌊y q⌋₊)) h1
  have hlog2 : 1 / Real.log 2 ≤ 2 := by
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]; linarith
  have hinvNq : ∀ q, 1 / Real.log (⌊y q⌋₊ : ℝ) ≤ 1 / Real.log 2 := fun q => by
    apply one_div_le_one_div_of_le (Real.log_pos (by norm_num))
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hNq2 q)
  have hmono : ∀ k ∈ Ico 2 ⌊x⌋₊, 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
    have h1 : 0 < Real.log k := Real.log_pos (by linarith)
    have h2 : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have := one_div_le_one_div_of_le h1 h2
    linarith
  have hpt : ∀ q ∈ Icc 1 Q,
      |(primeCountingAP (y q) q (j q) : ℝ) - logIntegral (y q) / q.totient| ≤
      2 * |Gq ⌊y q⌋₊ q (j q)| +
        ∑ k ∈ Ico 2 ⌊x⌋₊, |Gq k q (j q)| * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) + 3 := by
    intro q hq
    have h1 := abs_pi_sub_li_le (y q) (hy q).1 q (j q) (Finset.mem_Icc.mp hq).1
    have h2 : |Gq ⌊y q⌋₊ q (j q)| * (1 / Real.log (⌊y q⌋₊ : ℝ)) ≤ 2 * |Gq ⌊y q⌋₊ q (j q)| := by
      calc _ ≤ |Gq ⌊y q⌋₊ q (j q)| * 2 :=
            mul_le_mul_of_nonneg_left ((hinvNq q).trans hlog2) (abs_nonneg _)
        _ = _ := by ring
    have h3 : ∑ k ∈ Ico 2 ⌊y q⌋₊, |Gq k q (j q)| * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) ≤
        ∑ k ∈ Ico 2 ⌊x⌋₊, |Gq k q (j q)| * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (hNqN q))
        (fun k hk _ => mul_nonneg (abs_nonneg _) (hmono k hk))
    linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmid := mid_sum ⌊x⌋₊ hN2 (Icc 1 Q) j M hM
  have hmid2 : M * (1 / Real.log 2) ≤ 2 * M := by nlinarith
  -- the boundary terms
  have hper : ∀ q ∈ Icc 1 Q, |Gq ⌊y q⌋₊ q (j q)| ≤
      |Gq (s * (⌊y q⌋₊ / s)) q (j q)| +
        (Real.log x * (s * (1 / (q : ℝ)) + 1) + s * (1 / (q.totient : ℝ))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    set n := ⌊y q⌋₊ with hn
    have hmn : s * (n / s) ≤ n := Nat.mul_div_le n s
    have hlt : n - s * (n / s) < s := by
      have h1 := Nat.div_add_mod n s
      have h2 := Nat.mod_lt n (show 0 < s by omega)
      omega
    have hinc := abs_Gq_sub_le (s * (n / s)) n q (j q) hq1 hmn
    have hd : (((n - s * (n / s) : ℕ)) : ℝ) ≤ s := by exact_mod_cast hlt.le
    have hlogn := hlogNq q
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have e1 : (((n - s * (n / s) : ℕ)) : ℝ) / q ≤ s * (1 / (q : ℝ)) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_right hd (by positivity)
    have e2 : (((n - s * (n / s) : ℕ)) : ℝ) / q.totient ≤ s * (1 / (q.totient : ℝ)) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_right hd (by positivity)
    have e3 : Real.log (n : ℝ) * ((((n - s * (n / s) : ℕ)) : ℝ) / q + 1) ≤
        Real.log x * (s * (1 / (q : ℝ)) + 1) := by
      have : 0 ≤ Real.log x := hlogn0.trans hlogn
      calc _ ≤ Real.log (n : ℝ) * (s * (1 / (q : ℝ)) + 1) := by gcongr
        _ ≤ _ := by gcongr
    have := abs_sub_abs_le_abs_sub (Gq n q (j q)) (Gq (s * (n / s)) q (j q))
    linarith
  have hgrid := grid_sum (Icc 1 Q) (fun q => ⌊y q⌋₊) j ⌊x⌋₊ s hNqN M hMall
  have hS1 : ∑ q ∈ Icc 1 Q, (1 / (q : ℝ)) ≤ 1 + Real.log Q := by
    have hIcc : Icc 1 Q = Ioc 0 Q := by ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc]; exact harm_le Q
  have hS2 : ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) ≤ (1 + Real.log Q) ^ 2 := by
    have hIcc : Icc 1 Q = Ioc 0 Q := by ext q; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc]; exact sum_inv_totient_le Q
  have hinc : ∑ q ∈ Icc 1 Q, (Real.log x * (s * (1 / (q : ℝ)) + 1) + s * (1 / (q.totient : ℝ))) ≤
      Real.log x * (s * (1 + Real.log Q) + Q) + s * (1 + Real.log Q) ^ 2 := by
    have e : ∑ q ∈ Icc 1 Q, (Real.log x * (s * (1 / (q : ℝ)) + 1) + s * (1 / (q.totient : ℝ))) =
        Real.log x * (s * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ)) + Q) +
          s * ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Nat.card_Icc, ← Finset.mul_sum, nsmul_eq_mul]
      simp
    rw [e]
    have hx1 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hs0 : (0 : ℝ) ≤ s := by positivity
    gcongr
  have hbd : ∑ q ∈ Icc 1 Q, |Gq ⌊y q⌋₊ q (j q)| ≤
      (((⌊x⌋₊ / s : ℕ) : ℝ) + 1) * M +
        (Real.log x * (s * (1 + Real.log Q) + Q) + s * (1 + Real.log Q) ^ 2) := by
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_add_distrib]
    linarith
  have h3 : ∑ q ∈ Icc 1 Q, (3 : ℝ) = 3 * Q := by simp [mul_comm]
  rw [h3]
  nlinarith

end ABCarmichael.P186V.transfer
end

section
namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots Finset Real
open scoped ArithmeticFunction.vonMangoldt

private theorem one_le_log_of (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem log_nat_le (Q : ℕ) (x : ℝ) (hQ : (Q : ℝ) ≤ x) (hx : 1 ≤ Real.log x) :
    Real.log (Q : ℝ) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos Q with h0 | h0
  · rw [h0]; simp; linarith
  · exact Real.log_le_log (by exact_mod_cast h0) hQ

/-- `∑_q |G_q(k)|` in terms of `∑_q |ψ(k;q,a) - k/φ(q)|`. -/
private theorem Gq_sum_le (x : ℝ) (Q k : ℕ) (j : ℕ → ℕ) (hk2 : 2 ≤ k) (hkx : (k : ℝ) ≤ x) :
    ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤
      ∑ q ∈ Icc 1 Q, |psiAP k q (j q) - k / q.totient| + Q * (2 * √x * Real.log x + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hstep : ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤ ∑ q ∈ Icc 1 Q, |psiAP k q (j q) - k / q.totient| +
      (Icc 1 Q).card * (2 * √(k : ℝ) * Real.log k + 1) := by
    calc ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤ ∑ q ∈ Icc 1 Q, (|psiAP k q (j q) - k / q.totient| +
          (2 * √(k : ℝ) * Real.log k + 1)) :=
          Finset.sum_le_sum fun q hq => abs_Gq_le k q (j q) (by omega) (Finset.mem_Icc.mp hq).1
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Icc 1 Q).card : ℝ) = Q := by simp
  rw [hcard] at hstep
  have hlogk : Real.log k ≤ Real.log x := Real.log_le_log hk0 hkx
  have hlk0 := Real.log_natCast_nonneg k
  have hsq : √(k : ℝ) ≤ √x := Real.sqrt_le_sqrt hkx
  have h3 : (Q : ℝ) * (2 * √(k : ℝ) * Real.log k + 1) ≤ Q * (2 * √x * Real.log x + 1) := by
    gcongr
  linarith

/-- The trivial regime: `k ≤ κ`. -/
private theorem regime_a (x κ : ℝ) (hx : 2 ≤ x) (hκ : κ ≤ x) (Q : ℕ) (j : ℕ → ℕ) (k : ℕ) (hk2 : 2 ≤ k)
    (hkκ : (k : ℝ) ≤ κ) :
    ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤
      Real.log x * (κ * (1 + Real.log Q) + Q) + κ * (1 + Real.log Q) ^ 2 +
        Q * (2 * √x * Real.log x + 1) := by
  have hkx : (k : ℝ) ≤ x := hkκ.trans hκ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hκ0 : 0 ≤ κ := hk0.le.trans hkκ
  have h0 := Gq_sum_le x Q k j hk2 hkx
  have h1 := sum_psiAP_trivial k Q (Icc 1 Q) (subset_refl _) j
  have hlogk : Real.log k ≤ Real.log x := Real.log_le_log hk0 hkx
  have hlogQ0 := Real.log_natCast_nonneg Q
  have hlk0 := Real.log_natCast_nonneg k
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hlx0 : 0 ≤ Real.log x := hlk0.trans hlogk
  have h2 : Real.log k * (k * (1 + Real.log Q) + Q) + k * (1 + Real.log Q) ^ 2 ≤
      Real.log x * (κ * (1 + Real.log Q) + Q) + κ * (1 + Real.log Q) ^ 2 := by
    gcongr
  linarith

private theorem Qfact (x B : ℝ) (n : ℕ) (hL : 1 ≤ Real.log x) (hx : 0 < x) (hB : (n : ℝ) ≤ B) :
    (⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B)⌋₊ : ℝ) * Real.log x ^ n ≤ x ^ (1 / 2 : ℝ) := by
  have hL0 : 0 < Real.log x := by linarith
  have h1 : (⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B)⌋₊ : ℝ) ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-B) :=
    Nat.floor_le (by positivity)
  have h2 : Real.log x ^ (-B) ≤ Real.log x ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h3 : Real.log x ^ (-(n : ℝ)) * Real.log x ^ n = 1 := by
    rw [Real.rpow_neg hL0.le, Real.rpow_natCast]; field_simp
  have hp : 0 ≤ Real.log x ^ n := by positivity
  have hx2 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
  calc _ ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-B) * Real.log x ^ n :=
        mul_le_mul_of_nonneg_right h1 hp
    _ ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-(n : ℝ)) * Real.log x ^ n := by gcongr
    _ = x ^ (1 / 2 : ℝ) := by rw [mul_assoc, h3, mul_one]

end ABCarmichael.P186V.transfer
end

section
namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots Finset Real
open scoped ArithmeticFunction.vonMangoldt

/-- The uniform bound `M` for `∑_q |G_q(k)|` (large `x`). -/
private theorem Mbound (A' : ℕ) (B₀ C₀ : ℝ) (hB₀ : 0 < B₀)
    (h₀ : ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B₀)⌋₊,
          |psiAP X q (a q) - X / q.totient| ≤ C₀ * (X * Real.log X ^ (-((2 * A' + 3 : ℕ) : ℝ))))
    (x L : ℝ) (hLx : Real.log x = L) (hx5 : 5 ≤ x) (hthr : L ^ (2 * A' + 5) ≤ x ^ (1 / 2 : ℝ))
    (Q : ℕ) (hQdef : Q = ⌊x ^ (1 / 2 : ℝ) * L ^ (-(B₀ + ((2 * A' + 5 : ℕ) : ℝ)))⌋₊)
    (j : ℕ → ℕ) (hj : ∀ q, Nat.Coprime (j q) q) (k : ℕ) (hk2 : 2 ≤ k) (hkx : (k : ℝ) ≤ x) :
    L ^ (2 * A' + 3) * ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤
      (10 + max C₀ 0 * 2 ^ (2 * A' + 3)) * x := by
  have hL1 : 1 ≤ L := by rw [← hLx]; exact one_le_log_of x (by linarith)
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hD1 : 1 ≤ L ^ (2 * A' + 3) := one_le_pow₀ hL1
  have hD0 : 0 < L ^ (2 * A' + 3) := by linarith
  have hsqx : x ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow x).symm
  rw [hsqx] at hthr hQdef
  have hsx1 : 1 ≤ √x := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  have hsx0 : 0 < √x := by linarith
  have hsxx : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hsxle : √x ≤ x := by nlinarith
  have hQ : (Q : ℝ) * L ^ (2 * A' + 4) ≤ √x := by
    have := Qfact x (B₀ + ((2 * A' + 5 : ℕ) : ℝ)) (2 * A' + 4) (by rw [hLx]; exact hL1) hx0
      (by push_cast; linarith)
    rw [hLx, hsqx] at this
    rw [hQdef]; exact this
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hQle : (Q : ℝ) ≤ √x := by
    have : (Q : ℝ) ≤ Q * L ^ (2 * A' + 4) := le_mul_of_one_le_right hQ0 (one_le_pow₀ hL1)
    linarith
  have hlogQ : Real.log Q ≤ L := by
    rw [← hLx]; exact log_nat_le Q x (hQle.trans hsxle) (by rw [hLx]; exact hL1)
  have hlogQ0 := Real.log_natCast_nonneg Q
  have hE : L ^ (2 * A' + 3) * ((Q : ℝ) * (2 * √x * L + 1)) ≤ 3 * x := by
    have h1 : (Q : ℝ) * (2 * √x * L + 1) ≤ 3 * (Q * √x * L) := by
      have : 1 ≤ √x * L := by nlinarith
      nlinarith
    calc _ ≤ L ^ (2 * A' + 3) * (3 * (Q * √x * L)) := mul_le_mul_of_nonneg_left h1 hD0.le
      _ = 3 * (√x * (Q * L ^ (2 * A' + 4))) := by ring
      _ ≤ 3 * (√x * √x) := by gcongr
      _ = 3 * x := by rw [hsxx]
  have hK : 10 ≤ 10 + max C₀ 0 * 2 ^ (2 * A' + 3) := by
    have : 0 ≤ max C₀ 0 * 2 ^ (2 * A' + 3) := by positivity
    linarith
  by_cases hcase : (k : ℝ) * L ^ (2 * A' + 5) ≤ x
  · -- regime (a): trivial bound
    have hP5 : 0 < L ^ (2 * A' + 5) := by positivity
    set κ := x / L ^ (2 * A' + 5) with hκdef
    have hκ : κ ≤ x := div_le_self hx0.le (one_le_pow₀ hL1)
    have hkκ : (k : ℝ) ≤ κ := by rw [hκdef, le_div_iff₀ hP5]; exact hcase
    have hκ0 : 0 ≤ κ := by positivity
    have hr := regime_a x κ (by linarith) hκ Q j k hk2 hkκ
    rw [hLx] at hr
    have ha : 1 + Real.log Q ≤ 2 * L := by linarith
    have ha0 : 0 ≤ 1 + Real.log Q := by linarith
    have hDκ : L ^ (2 * A' + 3) * L ^ 2 * κ = x := by
      rw [hκdef]; field_simp; ring
    have hmain : L ^ (2 * A' + 3) * (L * (κ * (1 + Real.log Q) + Q) + κ * (1 + Real.log Q) ^ 2 +
        Q * (2 * √x * L + 1)) ≤ 10 * x := by
      have h1 : L * (κ * (1 + Real.log Q) + Q) + κ * (1 + Real.log Q) ^ 2 + Q * (2 * √x * L + 1) ≤
          L * (κ * (2 * L) + Q) + κ * (2 * L) ^ 2 + Q * (2 * √x * L + 1) := by gcongr
      calc _ ≤ L ^ (2 * A' + 3) * (L * (κ * (2 * L) + Q) + κ * (2 * L) ^ 2 +
              Q * (2 * √x * L + 1)) := mul_le_mul_of_nonneg_left h1 hD0.le
        _ = 6 * (L ^ (2 * A' + 3) * L ^ 2 * κ) + (Q * L ^ (2 * A' + 4)) +
              L ^ (2 * A' + 3) * (Q * (2 * √x * L + 1)) := by ring
        _ ≤ 6 * x + √x + 3 * x := by rw [hDκ]; linarith
        _ ≤ 10 * x := by linarith
    calc L ^ (2 * A' + 3) * ∑ q ∈ Icc 1 Q, |Gq k q (j q)|
        ≤ L ^ (2 * A' + 3) * (L * (κ * (1 + Real.log Q) + Q) + κ * (1 + Real.log Q) ^ 2 +
            Q * (2 * √x * L + 1)) := mul_le_mul_of_nonneg_left hr hD0.le
      _ ≤ 10 * x := hmain
      _ ≤ _ := by nlinarith
  · -- regime (b): the Bombieri–Vinogradov bound for `ψ` at `k`
    push Not at hcase
    have hb1 : 1 ≤ L ^ (2 * A' + 5) := one_le_pow₀ hL1
    have hk_sqrt : √x < k := by
      by_contra hcon
      push Not at hcon
      have h1 : (k : ℝ) * L ^ (2 * A' + 5) ≤ (k : ℝ) * √x :=
        mul_le_mul_of_nonneg_left hthr (Nat.cast_nonneg k)
      have h2 : (k : ℝ) * √x ≤ √x * √x := mul_le_mul_of_nonneg_right hcon hsx0.le
      linarith
    have hsx2 : 2 < √x := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hk3 : 3 ≤ k := by
      have h2k : 2 < k := by exact_mod_cast (show (2 : ℝ) < k by linarith)
      omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlogk_lo : L / 2 ≤ Real.log k := by
      have := Real.log_le_log hsx0 hk_sqrt.le
      rw [Real.log_sqrt hx0.le, hLx] at this
      linarith
    have hlogk_hi : Real.log k ≤ L := by
      rw [← hLx]; exact Real.log_le_log hk0 hkx
    have hlogk_pos : 0 < Real.log k := by linarith
    have hh := h₀ k hk3 j hj
    have hQ1 : (Q : ℝ) ≤ √x * L ^ (-(B₀ + ((2 * A' + 5 : ℕ) : ℝ))) := by
      rw [hQdef]; exact Nat.floor_le (by positivity)
    have hsplit : L ^ (-(B₀ + ((2 * A' + 5 : ℕ) : ℝ))) = L ^ (-B₀) * (L ^ (2 * A' + 5))⁻¹ := by
      rw [neg_add, Real.rpow_add hL0]
      congr 1
      rw [Real.rpow_neg hL0.le, Real.rpow_natCast]
    have hk_ge : x / L ^ (2 * A' + 5) ≤ k := by
      rw [div_le_iff₀ (by positivity)]; exact hcase.le
    have hk12 : (x / L ^ (2 * A' + 5)) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hk_ge (by norm_num)
    have hdiv : (x / L ^ (2 * A' + 5)) ^ (1 / 2 : ℝ) =
        x ^ (1 / 2 : ℝ) / (L ^ (2 * A' + 5)) ^ (1 / 2 : ℝ) :=
      Real.div_rpow hx0.le (by positivity) _
    have hroot : (L ^ (2 * A' + 5)) ^ (1 / 2 : ℝ) ≤ L ^ (2 * A' + 5) :=
      Real.rpow_le_self_of_one_le hb1 (by norm_num)
    have hroot0 : 0 < (L ^ (2 * A' + 5)) ^ (1 / 2 : ℝ) := by positivity
    have hk12' : √x / L ^ (2 * A' + 5) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
      calc √x / L ^ (2 * A' + 5) ≤ √x / (L ^ (2 * A' + 5)) ^ (1 / 2 : ℝ) := by gcongr
        _ = x ^ (1 / 2 : ℝ) / (L ^ (2 * A' + 5)) ^ (1 / 2 : ℝ) := by rw [hsqx]
        _ = (x / L ^ (2 * A' + 5)) ^ (1 / 2 : ℝ) := hdiv.symm
        _ ≤ _ := hk12
    have hlogpow : L ^ (-B₀) ≤ Real.log k ^ (-B₀) :=
      Real.rpow_le_rpow_of_nonpos hlogk_pos hlogk_hi (by linarith)
    have hQk : (Q : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) * Real.log k ^ (-B₀) := by
      calc (Q : ℝ) ≤ √x * (L ^ (-B₀) * (L ^ (2 * A' + 5))⁻¹) := by rw [← hsplit]; exact hQ1
        _ = (√x / L ^ (2 * A' + 5)) * L ^ (-B₀) := by rw [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul hk12' hlogpow (by positivity) (by positivity)
    have hsub : Icc 1 Q ⊆ Icc 1 ⌊(k : ℝ) ^ (1 / 2 : ℝ) * Real.log k ^ (-B₀)⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.le_floor hQk)
    have hψ : ∑ q ∈ Icc 1 Q, |psiAP k q (j q) - k / q.totient| ≤
        C₀ * (k * Real.log k ^ (-((2 * A' + 3 : ℕ) : ℝ))) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hh
    have hpow : Real.log k ^ (-((2 * A' + 3 : ℕ) : ℝ)) ≤ 2 ^ (2 * A' + 3) / L ^ (2 * A' + 3) := by
      rw [Real.rpow_neg hlogk_pos.le, Real.rpow_natCast]
      have h1 : (L / 2) ^ (2 * A' + 3) ≤ Real.log k ^ (2 * A' + 3) :=
        pow_le_pow_left₀ (by positivity) hlogk_lo _
      calc (Real.log k ^ (2 * A' + 3))⁻¹ ≤ ((L / 2) ^ (2 * A' + 3))⁻¹ :=
            inv_anti₀ (by positivity) h1
        _ = 2 ^ (2 * A' + 3) / L ^ (2 * A' + 3) := by rw [div_pow, inv_div]
    have hP0 : 0 ≤ Real.log k ^ (-((2 * A' + 3 : ℕ) : ℝ)) := by positivity
    have hC : C₀ ≤ max C₀ 0 := le_max_left _ _
    have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
    have hψ2 : L ^ (2 * A' + 3) * ∑ q ∈ Icc 1 Q, |psiAP k q (j q) - k / q.totient| ≤
        max C₀ 0 * 2 ^ (2 * A' + 3) * x := by
      have h1 : C₀ * (k * Real.log k ^ (-((2 * A' + 3 : ℕ) : ℝ))) ≤
          max C₀ 0 * (x * (2 ^ (2 * A' + 3) / L ^ (2 * A' + 3))) := by
        calc _ ≤ max C₀ 0 * (k * Real.log k ^ (-((2 * A' + 3 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hC (by positivity)
          _ ≤ _ := by gcongr
      calc _ ≤ L ^ (2 * A' + 3) * (max C₀ 0 * (x * (2 ^ (2 * A' + 3) / L ^ (2 * A' + 3)))) :=
            mul_le_mul_of_nonneg_left (hψ.trans h1) hD0.le
        _ = _ := by field_simp
    have hG := Gq_sum_le x Q k j hk2 hkx
    rw [hLx] at hG
    calc L ^ (2 * A' + 3) * ∑ q ∈ Icc 1 Q, |Gq k q (j q)|
        ≤ L ^ (2 * A' + 3) * (∑ q ∈ Icc 1 Q, |psiAP k q (j q) - k / q.totient| +
            Q * (2 * √x * L + 1)) := mul_le_mul_of_nonneg_left hG hD0.le
      _ = L ^ (2 * A' + 3) * ∑ q ∈ Icc 1 Q, |psiAP k q (j q) - k / q.totient| +
            L ^ (2 * A' + 3) * (Q * (2 * √x * L + 1)) := by ring
      _ ≤ max C₀ 0 * 2 ^ (2 * A' + 3) * x + 3 * x := by linarith
      _ ≤ _ := by nlinarith

end ABCarmichael.P186V.transfer
end

section
namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots Finset Real
open scoped ArithmeticFunction.vonMangoldt

private theorem asm_b1 (pa L x K nN M : ℝ) (hL1 : 1 ≤ L) (hpa : 1 ≤ pa) (hnN0 : 0 ≤ nN)
    (hnN : nN ≤ pa * L ^ 3) (hM0 : 0 ≤ M) (hM : pa * (pa * L ^ 3) * M ≤ K * x) :
    pa * ((nN + 2) * M) ≤ 3 * (K * x) := by
  have h1 : 1 ≤ pa * L ^ 3 := by
    have : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    nlinarith
  have h2 : nN + 2 ≤ 3 * (pa * L ^ 3) := by linarith
  calc pa * ((nN + 2) * M) ≤ pa * ((3 * (pa * L ^ 3)) * M) := by gcongr
    _ = 3 * (pa * (pa * L ^ 3) * M) := by ring
    _ ≤ 3 * (K * x) := by linarith

private theorem asm_wu (pa L x u : ℝ) (hL1 : 1 ≤ L) (hpa : 1 ≤ pa) (hu0 : 0 ≤ u)
    (hu : u * (pa * L ^ 3) = x) : pa * L ^ 2 * u ≤ x := by
  have h1 : 0 ≤ pa * L ^ 2 * u := by positivity
  have h2 : pa * L ^ 2 * u * 1 ≤ pa * L ^ 2 * u * L := by gcongr
  nlinarith

private theorem asm_b2 (pa L x r C₂ Q lg s u : ℝ) (hL1 : 1 ≤ L) (hpa : 1 ≤ pa)
    (hQ0 : 0 ≤ Q) (hQr : Q ≤ r) (hr0 : 0 ≤ r) (hxr : r * r = x) (hlg0 : 0 ≤ lg) (hlg : lg ≤ L)
    (hs : s ≤ u + 1) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) (hwu : pa * L ^ 2 * u ≤ x)
    (hpoly : pa * L ^ 2 ≤ C₂ * r) (hC₂ : 0 ≤ C₂) :
    pa * (L * (s * (1 + lg) + Q)) ≤ 2 * x + 2 * (C₂ * r) + C₂ * x := by
  have hw0 : 0 ≤ pa * L ^ 2 := by positivity
  have h1 : pa * (L * (s * (1 + lg))) ≤ 2 * (pa * L ^ 2) * s := by
    have : 1 + lg ≤ 2 * L := by linarith
    calc pa * (L * (s * (1 + lg))) ≤ pa * (L * (s * (2 * L))) := by gcongr
      _ = 2 * (pa * L ^ 2) * s := by ring
  have h2 : 2 * (pa * L ^ 2) * s ≤ 2 * (pa * L ^ 2 * u) + 2 * (pa * L ^ 2) := by
    have : pa * L ^ 2 * s ≤ pa * L ^ 2 * (u + 1) := mul_le_mul_of_nonneg_left hs hw0
    nlinarith
  have h3 : pa * (L * Q) ≤ C₂ * x := by
    have hLL : L ≤ L ^ 2 := by nlinarith
    calc pa * (L * Q) ≤ pa * (L ^ 2 * Q) := by gcongr
      _ = (pa * L ^ 2) * Q := by ring
      _ ≤ (C₂ * r) * r := by gcongr
      _ = C₂ * x := by rw [mul_assoc, hxr]
  calc pa * (L * (s * (1 + lg) + Q)) = pa * (L * (s * (1 + lg))) + pa * (L * Q) := by ring
    _ ≤ _ := by nlinarith

private theorem asm_b3 (pa L x r C₂ lg s u : ℝ) (hL1 : 1 ≤ L) (hpa : 1 ≤ pa)
    (hlg0 : 0 ≤ lg) (hlg : lg ≤ L)
    (hs : s ≤ u + 1) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u) (hwu : pa * L ^ 2 * u ≤ x)
    (hpoly : pa * L ^ 2 ≤ C₂ * r) :
    pa * (s * (1 + lg) ^ 2) ≤ 4 * x + 4 * (C₂ * r) := by
  have hw0 : 0 ≤ pa * L ^ 2 := by positivity
  have h1 : pa * (s * (1 + lg) ^ 2) ≤ 4 * (pa * L ^ 2) * s := by
    have h2 : 1 + lg ≤ 2 * L := by linarith
    have : (1 + lg) ^ 2 ≤ (2 * L) ^ 2 := by gcongr
    calc pa * (s * (1 + lg) ^ 2) ≤ pa * (s * (2 * L) ^ 2) := by gcongr
      _ = 4 * (pa * L ^ 2) * s := by ring
  have : pa * L ^ 2 * s ≤ pa * L ^ 2 * (u + 1) := mul_le_mul_of_nonneg_left hs hw0
  nlinarith

private theorem asm_b4 (pa L x r C₂ Q : ℝ) (hL1 : 1 ≤ L) (hpa : 1 ≤ pa)
    (hQ0 : 0 ≤ Q) (hQr : Q ≤ r) (hr0 : 0 ≤ r) (hxr : r * r = x)
    (hpoly : pa * L ^ 2 ≤ C₂ * r) :
    pa * (3 * Q) ≤ 3 * (C₂ * x) := by
  have hLL : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have h1 : pa * Q ≤ pa * L ^ 2 * r := by
    calc pa * Q ≤ pa * r := by gcongr
      _ = pa * 1 * r := by ring
      _ ≤ pa * L ^ 2 * r := by gcongr
  have h2 : pa * L ^ 2 * r ≤ C₂ * r * r := by gcongr
  have : C₂ * r * r = C₂ * x := by rw [mul_assoc, hxr]
  nlinarith

private theorem assemble (pa L x r K C₂ Q lg s nN M u : ℝ)
    (hL1 : 1 ≤ L) (hpa : 1 ≤ pa) (hr1 : 1 ≤ r) (hrx : r ≤ x) (hxr : r * r = x)
    (hK : 0 ≤ K) (hC₂ : 0 ≤ C₂) (hQ0 : 0 ≤ Q) (hQr : Q ≤ r) (hlg0 : 0 ≤ lg) (hlg : lg ≤ L)
    (hnN0 : 0 ≤ nN) (hnN : nN ≤ pa * L ^ 3) (hu0 : 0 ≤ u) (hu : u * (pa * L ^ 3) = x)
    (hs : s ≤ u + 1) (hs0 : 0 ≤ s)
    (hM0 : 0 ≤ M) (hM : pa * (pa * L ^ 3) * M ≤ K * x) (hpoly : pa * L ^ 2 ≤ C₂ * r) :
    pa * (2 * ((nN + 2) * M + L * (s * (1 + lg) + Q) + s * (1 + lg) ^ 2) + 3 * Q) ≤
      (6 * K + 12 + 17 * C₂) * x := by
  have hwu := asm_wu pa L x u hL1 hpa hu0 hu
  have b1 := asm_b1 pa L x K nN M hL1 hpa hnN0 hnN hM0 hM
  have b2 := asm_b2 pa L x r C₂ Q lg s u hL1 hpa hQ0 hQr (by linarith) hxr hlg0 hlg hs hs0 hu0 hwu hpoly hC₂
  have b3 := asm_b3 pa L x r C₂ lg s u hL1 hpa hlg0 hlg hs hs0 hu0 hwu hpoly
  have b4 := asm_b4 pa L x r C₂ Q hL1 hpa hQ0 hQr (by linarith) hxr hpoly
  have hCr : C₂ * r ≤ C₂ * x := mul_le_mul_of_nonneg_left hrx hC₂
  have e : pa * (2 * ((nN + 2) * M + L * (s * (1 + lg) + Q) + s * (1 + lg) ^ 2) + 3 * Q) =
      2 * (pa * ((nN + 2) * M) + pa * (L * (s * (1 + lg) + Q)) + pa * (s * (1 + lg) ^ 2)) +
        pa * (3 * Q) := by ring
  rw [e]
  nlinarith

private theorem thr_lemma (n : ℕ) (C₁ x : ℝ) (hC₁ : ∀ y : ℝ, 1 ≤ y → (2 + Real.log y) ^ (n : ℝ) ≤ C₁ * y ^ (1 / 4 : ℝ))
    (hC₁0 : 0 < C₁) (hx : max 5 (C₁ ^ 4) ≤ x) : Real.log x ^ n ≤ x ^ (1 / 2 : ℝ) := by
  have hx5 : 5 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have e : (C₁ ^ 4) ^ (1 / 4 : ℝ) = C₁ := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hC₁0.le (by norm_num)
  have h1 : C₁ ≤ x ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hx)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [e] at this
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc Real.log x ^ n ≤ (2 + Real.log x) ^ n := pow_le_pow_left₀ hl0 (by linarith) n
    _ = (2 + Real.log x) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
    _ ≤ C₁ * x ^ (1 / 4 : ℝ) := hC₁ x (by linarith)
    _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num

private theorem poly_lemma (n : ℕ) (C₂ x : ℝ) (hC₂ : ∀ y : ℝ, 1 ≤ y → (2 + Real.log y) ^ (n : ℝ) ≤ C₂ * y ^ (1 / 2 : ℝ))
    (hx : 5 ≤ x) : Real.log x ^ n ≤ C₂ * √x := by
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc Real.log x ^ n ≤ (2 + Real.log x) ^ n := pow_le_pow_left₀ hl0 (by linarith) n
    _ = (2 + Real.log x) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
    _ ≤ C₂ * x ^ (1 / 2 : ℝ) := hC₂ x (by linarith)
    _ = C₂ * √x := by rw [Real.sqrt_eq_rpow]

end ABCarmichael.P186V.transfer
end

section
namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots Finset Real
open scoped ArithmeticFunction.vonMangoldt

private theorem big_M (A' : ℕ) (B₀ C₀ : ℝ) (hB₀ : 0 < B₀)
    (h₀ : ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B₀)⌋₊,
          |psiAP X q (a q) - X / q.totient| ≤ C₀ * (X * Real.log X ^ (-((2 * A' + 3 : ℕ) : ℝ))))
    (x L : ℝ) (hLx : Real.log x = L) (hx5 : 5 ≤ x) (hthr : L ^ (2 * A' + 5) ≤ x ^ (1 / 2 : ℝ))
    (Q : ℕ) (hQdef : Q = ⌊x ^ (1 / 2 : ℝ) * L ^ (-(B₀ + ((2 * A' + 5 : ℕ) : ℝ)))⌋₊)
    (j : ℕ → ℕ) (hj : ∀ q, Nat.Coprime (j q) q) (k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ ⌊x⌋₊) :
    ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤
      (10 + max C₀ 0 * 2 ^ (2 * A' + 3)) * x / (L ^ A' * (L ^ A' * L ^ 3)) := by
  have hL1 : 1 ≤ L := by rw [← hLx]; exact one_le_log_of x (by linarith)
  have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hkN
  have := Mbound A' B₀ C₀ hB₀ h₀ x L hLx hx5 hthr Q hQdef j hj k hk2 hkx
  have hD : L ^ A' * (L ^ A' * L ^ 3) = L ^ (2 * A' + 3) := by ring
  rw [hD, le_div_iff₀ (by positivity)]
  linarith

private theorem big_step (A' : ℕ) (B₀ C₀ C₂ : ℝ) (hB₀ : 0 < B₀) (hC₂ : 0 ≤ C₂)
    (h₀ : ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B₀)⌋₊,
          |psiAP X q (a q) - X / q.totient| ≤ C₀ * (X * Real.log X ^ (-((2 * A' + 3 : ℕ) : ℝ))))
    (x : ℝ) (hx5 : 5 ≤ x)
    (hthr : Real.log x ^ (2 * A' + 5) ≤ x ^ (1 / 2 : ℝ))
    (hpoly : Real.log x ^ (A' + 2) ≤ C₂ * √x)
    (y : ℕ → ℝ) (j : ℕ → ℕ) (hy : ∀ q, 2 ≤ y q ∧ y q ≤ x) (hj : ∀ q, Nat.Coprime (j q) q) :
    ∑ q ∈ Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-(B₀ + ((2 * A' + 5 : ℕ) : ℝ)))⌋₊,
      |(primeCountingAP (y q) q (j q) : ℝ) - logIntegral (y q) / q.totient| ≤
      (6 * (10 + max C₀ 0 * 2 ^ (2 * A' + 3)) + 12 + 17 * C₂) * x / Real.log x ^ A' := by
  obtain ⟨L, hLx⟩ : ∃ L, Real.log x = L := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = ⌊x ^ (1 / 2 : ℝ) *
      Real.log x ^ (-(B₀ + ((2 * A' + 5 : ℕ) : ℝ)))⌋₊ := ⟨_, rfl⟩
  rw [← hQdef, hLx]
  rw [hLx] at hthr hpoly hQdef
  have hL1 : 1 ≤ L := by rw [← hLx]; exact one_le_log_of x (by linarith)
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hsx0 : 0 < √x := Real.sqrt_pos.mpr hx0
  have hsxx : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hsx1 : 1 ≤ √x := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  have hsxle : √x ≤ x := by nlinarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hQr : (Q : ℝ) ≤ √x := by
    have := Qfact x (B₀ + ((2 * A' + 5 : ℕ) : ℝ)) 0 (by rw [hLx]; exact hL1) hx0
      (by have := Nat.cast_nonneg (α := ℝ) A'; push_cast; linarith)
    rw [hLx, pow_zero, mul_one, ← hQdef, ← Real.sqrt_eq_rpow] at this
    exact this
  have hlg : Real.log Q ≤ L := by
    rw [← hLx]; exact log_nat_le Q x (hQr.trans hsxle) (by rw [hLx]; exact hL1)
  have hlg0 := Real.log_natCast_nonneg Q
  have hpa : 1 ≤ L ^ A' := one_le_pow₀ hL1
  have hP : 0 < L ^ A' * L ^ 3 := by positivity
  obtain ⟨u, hudef⟩ : ∃ u, u = x / (L ^ A' * L ^ 3) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hudef]; positivity
  have hu : u * (L ^ A' * L ^ 3) = x := by rw [hudef]; exact div_mul_cancel₀ _ hP.ne'
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = ⌈u⌉₊ := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hsdef]; exact Nat.ceil_pos.mpr hu0
  have hsu : u ≤ s := by rw [hsdef]; exact Nat.le_ceil u
  have hsu' : (s : ℝ) ≤ u + 1 := by rw [hsdef]; exact (Nat.ceil_lt_add_one hu0.le).le
  have hs0 : (0 : ℝ) < s := by linarith
  have hKx : 0 ≤ 10 + max C₀ 0 * 2 ^ (2 * A' + 3) := by
    have : 0 ≤ max C₀ 0 := le_max_right _ _
    positivity
  have hM : ∀ k, 2 ≤ k → k ≤ ⌊x⌋₊ → ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤
      (10 + max C₀ 0 * 2 ^ (2 * A' + 3)) * x / (L ^ A' * (L ^ A' * L ^ 3)) :=
    fun k hk2 hkN => big_M A' B₀ C₀ hB₀ h₀ x L hLx hx5 hthr Q hQdef j hj k hk2 hkN
  have hmaster := master x (by linarith) Q s hs1 y j hy _ hM
  rw [hLx] at hmaster
  have hnN : (((⌊x⌋₊ / s : ℕ) : ℝ)) ≤ L ^ A' * L ^ 3 := by
    have h1 : (((⌊x⌋₊ / s : ℕ) : ℝ)) ≤ (⌊x⌋₊ : ℝ) / s := Nat.cast_div_le
    have h2 : (⌊x⌋₊ : ℝ) / s ≤ L ^ A' * L ^ 3 := by
      rw [div_le_iff₀ hs0]
      have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
      have h3 := mul_le_mul_of_nonneg_right hsu hP.le
      linarith
    linarith
  have hnN0 : 0 ≤ (((⌊x⌋₊ / s : ℕ) : ℝ)) := Nat.cast_nonneg _
  have hMM0 : 0 ≤ (10 + max C₀ 0 * 2 ^ (2 * A' + 3)) * x / (L ^ A' * (L ^ A' * L ^ 3)) := by
    positivity
  have hMM : L ^ A' * (L ^ A' * L ^ 3) *
      ((10 + max C₀ 0 * 2 ^ (2 * A' + 3)) * x / (L ^ A' * (L ^ A' * L ^ 3))) ≤
        (10 + max C₀ 0 * 2 ^ (2 * A' + 3)) * x := by
    rw [mul_div_cancel₀ _ (by positivity)]
  have hpoly' : L ^ A' * L ^ 2 ≤ C₂ * √x := by
    rw [← pow_add]; exact hpoly
  have hasm := assemble (L ^ A') L x (√x) (10 + max C₀ 0 * 2 ^ (2 * A' + 3)) C₂ Q (Real.log Q)
    (s : ℝ) _ _ u hL1 hpa hsx1 hsxle hsxx hKx hC₂ hQ0 hQr hlg0 hlg hnN0 hnN hu0.le hu hsu' hs0.le
    hMM0 hMM hpoly'
  rw [le_div_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hmaster (pow_pos hL0 A').le
  exact (mul_comm _ _).le.trans (h1.trans hasm)

private theorem big_case (A' : ℕ) (B₀ C₀ : ℝ) (hB₀ : 0 < B₀)
    (h₀ : ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B₀)⌋₊,
          |psiAP X q (a q) - X / q.totient| ≤ C₀ * (X * Real.log X ^ (-((2 * A' + 3 : ℕ) : ℝ)))) :
    ∃ x₀ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ (y : ℕ → ℝ) (j : ℕ → ℕ),
      (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
      ∑ q ∈ Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-(B₀ + ((2 * A' + 5 : ℕ) : ℝ)))⌋₊,
        |(primeCountingAP (y q) q (j q) : ℝ) - logIntegral (y q) / q.totient| ≤
        C * x / Real.log x ^ A' := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := polylog_le ((2 * A' + 5 : ℕ) : ℝ) (1 / 4) (by positivity) (by norm_num)
  obtain ⟨C₂, hC₂0, hC₂⟩ := polylog_le ((A' + 2 : ℕ) : ℝ) (1 / 2) (by positivity) (by norm_num)
  have hm : 0 ≤ max C₀ 0 := le_max_right _ _
  refine ⟨max 5 (C₁ ^ 4), 6 * (10 + max C₀ 0 * 2 ^ (2 * A' + 3)) + 12 + 17 * C₂, by positivity,
    fun x hx y j hy hj => ?_⟩
  have hx5 : 5 ≤ x := (le_max_left _ _).trans hx
  exact big_step A' B₀ C₀ C₂ hB₀ hC₂0.le h₀ x hx5 (thr_lemma _ C₁ x hC₁ hC₁0 hx)
    (poly_lemma _ C₂ x hC₂ hx5) y j hy hj

end ABCarmichael.P186V.transfer
end

section
namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots Finset Real
open scoped ArithmeticFunction.vonMangoldt

private theorem small_M (W x L r Q lg : ℝ) (hW : 1 ≤ W) (hx0 : 0 ≤ x) (hxW : x ≤ W) (hL0 : 0 ≤ L)
    (hLW : L ≤ W) (hr0 : 0 ≤ r) (hrW : r ≤ W) (hQ0 : 0 ≤ Q) (hQW : Q ≤ W) (hlg0 : 0 ≤ lg)
    (hlgW : lg ≤ W) :
    L * (x * (1 + lg) + Q) + x * (1 + lg) ^ 2 + Q * (2 * r * L + 1) ≤ 10 * W ^ 3 := by
  have ha : 1 + lg ≤ 2 * W := by linarith
  have ha0 : 0 ≤ 1 + lg := by linarith
  calc L * (x * (1 + lg) + Q) + x * (1 + lg) ^ 2 + Q * (2 * r * L + 1)
      ≤ W * (W * (2 * W) + W) + W * (2 * W) ^ 2 + W * (2 * W * W + 1) := by gcongr
    _ = 8 * W ^ 3 + W ^ 2 + W := by ring
    _ ≤ 10 * W ^ 3 := by
      have h1 : W ^ 2 ≤ W ^ 3 := pow_le_pow_right₀ hW (by norm_num)
      have h2 : W ≤ W ^ 3 := by nlinarith
      linarith

private theorem small_total (W nN L Q lg M : ℝ) (hW : 1 ≤ W) (hL0 : 0 ≤ L) (hLW : L ≤ W) (hQ0 : 0 ≤ Q)
    (hQW : Q ≤ W) (hlg0 : 0 ≤ lg) (hlgW : lg ≤ W) (hnN0 : 0 ≤ nN) (hnNW : nN ≤ W)
    (hM0 : 0 ≤ M) (hM : M ≤ 10 * W ^ 3) :
    2 * ((nN + 2) * M + L * (1 * (1 + lg) + Q) + 1 * (1 + lg) ^ 2) + 3 * Q ≤ 80 * W ^ 4 := by
  have ha : 1 + lg ≤ 2 * W := by linarith
  have ha0 : 0 ≤ 1 + lg := by linarith
  calc 2 * ((nN + 2) * M + L * (1 * (1 + lg) + Q) + 1 * (1 + lg) ^ 2) + 3 * Q
      ≤ 2 * ((W + 2) * (10 * W ^ 3) + W * (1 * (2 * W) + W) + 1 * (2 * W) ^ 2) + 3 * W := by
        gcongr
    _ = 20 * W ^ 4 + 40 * W ^ 3 + 14 * W ^ 2 + 3 * W := by ring
    _ ≤ 80 * W ^ 4 := by
      have h1 : W ^ 2 ≤ W ^ 4 := pow_le_pow_right₀ hW (by norm_num)
      have h2 : W ^ 3 ≤ W ^ 4 := pow_le_pow_right₀ hW (by norm_num)
      have h3 : W ≤ W ^ 4 := by nlinarith
      linarith

private theorem log_nat_le_self (Q : ℕ) : Real.log (Q : ℝ) ≤ Q := by
  rcases Nat.eq_zero_or_pos Q with h0 | h0
  · rw [h0]; simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Q by exact_mod_cast h0)
    linarith

private theorem small_bounds (B x₀ x : ℝ) (hB : 0 < B) (hx₀ : 2 ≤ x₀) (hx2 : 2 ≤ x) (hxx₀ : x ≤ x₀)
    (Q : ℕ) (hQ : Q = ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B)⌋₊) :
    (Q : ℝ) ≤ x₀ * (0.69 : ℝ) ^ (-B) ∧ √x ≤ x₀ := by
  have hx0 : 0 < x := by linarith
  have hsx0 : 0 < √x := Real.sqrt_pos.mpr hx0
  have hsxx : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hsx1 : 1 ≤ √x := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
  have hsxle : √x ≤ x := by nlinarith
  have hL : 0.69 < Real.log x := Real.log_two_gt_d9.trans_le (by
    exact Real.log_le_log (by norm_num) hx2) |>.trans_le' (by norm_num)
  refine ⟨?_, hsxle.trans hxx₀⟩
  have h1 : Real.log x ^ (-B) ≤ (0.69 : ℝ) ^ (-B) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hL.le (by linarith)
  have h2 : (Q : ℝ) ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-B) := by
    rw [hQ]; exact Nat.floor_le (by positivity)
  rw [← Real.sqrt_eq_rpow] at h2
  have h3 : (0 : ℝ) ≤ Real.log x ^ (-B) := by positivity
  have h4 : (0 : ℝ) ≤ (0.69 : ℝ) ^ (-B) := by positivity
  calc (Q : ℝ) ≤ √x * Real.log x ^ (-B) := h2
    _ ≤ x₀ * (0.69 : ℝ) ^ (-B) := by
      apply mul_le_mul (hsxle.trans hxx₀) h1 h3 (by linarith)

private theorem small_case (A B x₀ : ℝ) (hA : 0 < A) (hB : 0 < B) (hx₀ : 2 ≤ x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → x ≤ x₀ → ∀ (y : ℕ → ℝ) (j : ℕ → ℕ),
      (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
      ∑ q ∈ Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B)⌋₊,
        |(primeCountingAP (y q) q (j q) : ℝ) - logIntegral (y q) / q.totient| ≤
        C * x / Real.log x ^ A := by
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = x₀ * (1 + (0.69 : ℝ) ^ (-B)) + 1 := ⟨_, rfl⟩
  have h69 : (0 : ℝ) ≤ (0.69 : ℝ) ^ (-B) := by positivity
  have hW1 : 1 ≤ W := by rw [hWdef]; nlinarith
  refine ⟨40 * W ^ 4 * W ^ A, by positivity, fun x hx2 hxx₀ y j hy hj => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-B)⌋₊ := ⟨_, rfl⟩
  rw [← hQ]
  obtain ⟨hQb, hrb⟩ := small_bounds B x₀ x hB hx₀ hx2 hxx₀ Q hQ
  have hx0 : 0 < x := by linarith
  have hxW : x ≤ W := by rw [hWdef]; nlinarith
  have hQW : (Q : ℝ) ≤ W := by rw [hWdef]; nlinarith
  have hrW : √x ≤ W := by rw [hWdef]; nlinarith
  have hL69 : 0.69 < Real.log x := log_pos_of_two_le hx2
  have hL0 : 0 < Real.log x := by linarith
  have hLW : Real.log x ≤ W := by
    have := Real.log_le_sub_one_of_pos hx0; linarith
  have hlg0 := Real.log_natCast_nonneg Q
  have hlgW : Real.log (Q : ℝ) ≤ W := (log_nat_le_self Q).trans hQW
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hM : ∀ k, 2 ≤ k → k ≤ ⌊x⌋₊ → ∑ q ∈ Icc 1 Q, |Gq k q (j q)| ≤ 10 * W ^ 3 := by
    intro k hk2 hkN
    have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hkN
    have := regime_a x x hx2 le_rfl Q j k hk2 hkx
    exact this.trans (small_M W x (Real.log x) (√x) Q (Real.log Q) hW1 hx0.le hxW hL0.le hLW hr0
      hrW hQ0 hQW hlg0 hlgW)
  have hmaster := master x hx2 Q 1 le_rfl y j hy _ hM
  simp only [Nat.div_one, Nat.cast_one, one_mul] at hmaster
  have hN : ((⌊x⌋₊ : ℕ) : ℝ) ≤ W := (Nat.floor_le hx0.le).trans hxW
  have hM0 : (0 : ℝ) ≤ 10 * W ^ 3 := by positivity
  have htot := small_total W (⌊x⌋₊ : ℝ) (Real.log x) Q (Real.log Q) (10 * W ^ 3) hW1 hL0.le hLW
    hQ0 hQW hlg0 hlgW (Nat.cast_nonneg _) hN hM0 le_rfl
  simp only [one_mul] at htot
  rw [le_div_iff₀ (by positivity)]
  have hLA : Real.log x ^ A ≤ W ^ A := Real.rpow_le_rpow hL0.le hLW hA.le
  have hWA : 0 < W ^ A := by positivity
  have hLA0 : 0 < Real.log x ^ A := by positivity
  have hW4 : 0 ≤ W ^ 4 := by positivity
  calc _ ≤ 80 * W ^ 4 * Real.log x ^ A := mul_le_mul_of_nonneg_right (hmaster.trans htot) hLA0.le
    _ ≤ 80 * W ^ 4 * W ^ A := by gcongr
    _ ≤ 40 * W ^ 4 * W ^ A * x := by nlinarith [mul_nonneg hW4 hWA.le]

end ABCarmichael.P186V.transfer
end

section
namespace ABCarmichael.P186V.transfer
open ArtinPrimitiveRoots Finset Real
open scoped ArithmeticFunction.vonMangoldt

private theorem solution_aux
    (h : ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B)⌋₊,
          |ArtinPrimitiveRoots.psiAP X q (a q) - X / q.totient| ≤ C * (X * Real.log X ^ (-A)))
    (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ (y : ℕ → ℝ) (j : ℕ → ℕ), (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-B)⌋₊,
            |(primeCountingAP (y q) q (j q) : ℝ) - logIntegral (y q) / (Nat.totient q : ℝ)| ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨B₀, C₀, hB₀, hh⟩ := h (((2 * ⌈A⌉₊ + 3 : ℕ)) : ℝ) (by positivity)
  obtain ⟨x₀, C₁, hC₁0, hbig⟩ := big_case ⌈A⌉₊ B₀ C₀ hB₀ hh
  have hBpos : 0 < B₀ + ((2 * ⌈A⌉₊ + 5 : ℕ) : ℝ) := by positivity
  obtain ⟨C₂, hC₂0, hsmall⟩ := small_case A (B₀ + ((2 * ⌈A⌉₊ + 5 : ℕ) : ℝ)) (max x₀ 5) hA hBpos
    (by have := le_max_right x₀ 5; linarith)
  refine ⟨B₀ + ((2 * ⌈A⌉₊ + 5 : ℕ) : ℝ), max C₁ C₂, hBpos, fun x hx y j hy hj => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by have := log_pos_of_two_le hx; linarith
  have hLA : 0 < Real.log x ^ A := by positivity
  by_cases hxx : max x₀ 5 ≤ x
  · have h1 := hbig x ((le_max_left _ _).trans hxx) y j hy hj
    have hL1 : 1 ≤ Real.log x := one_le_log_of x (by have := le_max_right x₀ 5; linarith)
    have hpow : Real.log x ^ A ≤ Real.log x ^ ⌈A⌉₊ := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil A)
      rwa [Real.rpow_natCast] at this
    have hLA' : 0 < Real.log x ^ ⌈A⌉₊ := by positivity
    have hC : C₁ ≤ max C₁ C₂ := le_max_left _ _
    calc _ ≤ C₁ * x / Real.log x ^ ⌈A⌉₊ := h1
      _ ≤ max C₁ C₂ * x / Real.log x ^ ⌈A⌉₊ := by gcongr
      _ ≤ max C₁ C₂ * x / Real.log x ^ A :=
          div_le_div_of_nonneg_left (by have := le_max_right C₁ C₂; positivity) hLA hpow
  · push Not at hxx
    have h1 := hsmall x hx hxx.le y j hy hj
    refine h1.trans ?_
    rw [div_le_div_iff_of_pos_right hLA]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx0.le

end ABCarmichael.P186V.transfer
end

theorem _root_.P2MRelease.sol_ABCarmichael_p186v_transfer
    (h : ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 < B ∧ ∀ X : ℕ, 3 ≤ X → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ (-B)⌋₊,
          |ArtinPrimitiveRoots.psiAP X q (a q) - X / q.totient| ≤ C * (X * Real.log X ^ (-A)))
    (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ (y : ℕ → ℝ) (j : ℕ → ℕ), (∀ q, 2 ≤ y q ∧ y q ≤ x) → (∀ q, Nat.Coprime (j q) q) →
        ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-B)⌋₊,
            |(((Finset.range (⌊y q⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ p ≡ j q [MOD q])).card : ℝ) -
              (∫ t in (2 : ℝ)..(y q), 1 / Real.log t) / (Nat.totient q : ℝ)| ≤
          C * x / (Real.log x) ^ A :=
  ABCarmichael.P186V.transfer.solution_aux h A hA
