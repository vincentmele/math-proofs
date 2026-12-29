/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `HigherCarmichael.howe_assumption_corollary`, Prove2Me theorem d0f52ca5-1550-5c7d-97c4-9cab86ba5508
  https://prove2.me/theorems/d0f52ca5-1550-5c7d-97c4-9cab86ba5508
Submission 0a474d89-7494-48df-b8f0-9f200f41a7d0 by vincentmele,
  submitted 2026-12-24 17:09 UTC, accepted 2026-12-24 17:13 UTC.
Statement by vincentmele, published 2026-12-24 16:26 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 17:13 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_HigherCarmichael_howe_assumption_corollary`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ABCarmichael
import Definitions.Def_HigherCarmichael
import Theorems.Thm_ACarmichael_lcm_smooth_bound
import Theorems.Thm_HigherCarmichael_p210s_asymptotics
import Theorems.Thm_HigherCarmichael_howe_construction_grh
import Theorems.Thm_HigherCarmichael_howe_construction
open Real Filter
open scoped Topology

namespace HigherCarmichael

/-- `q ^ r - 1 ∣ (q ^ 2 - 1) * (q ^ 2 + q + 1)` for `r = 1, 2, 3`. -/
private lemma p210s_dvd (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    q ^ r - 1 ∣ (q ^ 2 - 1) * (q ^ 2 + q + 1) := by
  have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have h3 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ hq
  interval_cases r
  · refine Dvd.dvd.mul_right ⟨q + 1, ?_⟩ _
    rw [pow_one]
    zify [h2, hq]; ring
  · exact Dvd.intro _ rfl
  · refine ⟨q + 1, ?_⟩
    zify [h2, h3]; ring

private lemma p210s_cast_le (q : ℕ) (hq : 1 ≤ q) (T : ℝ) (hT : (q : ℝ) ≤ T) :
    ((((q ^ 2 - 1) * (q ^ 2 + q + 1) : ℕ)) : ℝ) ≤ 3 * T ^ 4 := by
  have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by linarith
  push_cast [Nat.cast_sub h2]
  have e : ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 + q + 1) ≤ 3 * (q : ℝ) ^ 4 := by
    nlinarith [pow_pos (show (0 : ℝ) < q by linarith) 2, pow_pos (show (0 : ℝ) < q by linarith) 3,
      pow_pos (show (0 : ℝ) < q by linarith) 4]
  have : (q : ℝ) ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hq0 hT 4
  linarith

private lemma p210s_L_facts (y u : ℝ) (hy : 1 ≤ y) (hu : 0 < u) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ (q : ℝ) < y ^ u ∧
      ∀ ℓ ∈ ((q ^ 2 - 1) * (q ^ 2 + q + 1) : ℕ).primeFactors, (ℓ : ℝ) ≤ y) :
    S.lcm (fun q => (q ^ 2 - 1) * (q ^ 2 + q + 1)) ≠ 0 ∧
    (∀ q ∈ S, ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
      q ^ r - 1 ∣ S.lcm (fun q => (q ^ 2 - 1) * (q ^ 2 + q + 1))) ∧
    (∀ p : ℕ, p.Prime → y < p → ¬ p ∣ S.lcm (fun q => (q ^ 2 - 1) * (q ^ 2 + q + 1))) ∧
    Real.log (S.lcm (fun q => (q ^ 2 - 1) * (q ^ 2 + q + 1)) : ℕ) ≤
      (y + 1) * (Real.log 3 + 4 * u * Real.log y) := by
  have hne : ∀ q ∈ S, (q ^ 2 - 1) * (q ^ 2 + q + 1) ≠ 0 := by
    intro q hq
    have := (hS q hq).1.two_le
    have h4 : 4 ≤ q ^ 2 := by nlinarith
    have : 0 < q ^ 2 - 1 := by omega
    positivity
  have hy0 : 0 < y := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨q, hq, h⟩
    exact hne q hq h
  · intro q hq r hr1 hr3
    exact (p210s_dvd q (hS q hq).1.one_lt.le r hr1 hr3).trans
      (Finset.dvd_lcm (f := fun q => (q ^ 2 - 1) * (q ^ 2 + q + 1)) hq)
  · intro p hp hpy hdvd
    have h1 := hdvd.trans (Finset.lcm_dvd_prod S (fun q => (q ^ 2 - 1) * (q ^ 2 + q + 1)))
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h1
    have : p ∈ ((q ^ 2 - 1) * (q ^ 2 + q + 1) : ℕ).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hp, hpq, hne q hq⟩
    have := (hS q hq).2.2 p this
    linarith
  · have h1 : (1 : ℝ) ≤ y ^ (4 * u) := Real.one_le_rpow hy (by linarith)
    have hB : (1 : ℝ) ≤ 3 * y ^ (4 * u) := by linarith
    have key := ACarmichael.lcm_smooth_bound S (fun q => (q ^ 2 - 1) * (q ^ 2 + q + 1)) y
      (3 * y ^ (4 * u)) hy0.le hB (by
        intro q hq
        refine ⟨hne q hq, ?_, (hS q hq).2.2⟩
        have := p210s_cast_le q (hS q hq).1.one_lt.le (y ^ u) (hS q hq).2.1.le
        have e : (y ^ u) ^ 4 = y ^ (4 * u) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num; ring_nf
        rw [e] at this; exact this)
    have hlogB : Real.log (3 * y ^ (4 * u)) = Real.log 3 + 4 * u * Real.log y := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hy0]
    have hlogB0 : 0 ≤ Real.log (3 * y ^ (4 * u)) := Real.log_nonneg hB
    have hpi : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ y + 1 := by
      have a : Nat.primeCounting ⌊y⌋₊ ≤ ⌊y⌋₊ + 1 := by
        unfold Nat.primeCounting Nat.primeCounting'; exact Nat.count_le _
      have b : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
      have : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (⌊y⌋₊ : ℝ) + 1 := by exact_mod_cast a
      linarith
    rw [hlogB] at key hlogB0
    calc _ ≤ _ := key
      _ ≤ (y + 1) * (Real.log 3 + 4 * u * Real.log y) := mul_le_mul_of_nonneg_right hpi hlogB0


private lemma p210s_div1 (A K c Y : ℝ) (hK : 0 < K) (hY : Y ≤ 4 * K * c) (hA : A * (4 * K) ≤ Y) : A ≤ c := by
  have : A * (4 * K) ≤ c * (4 * K) := by linarith
  exact le_of_mul_le_mul_right this (by positivity)

private lemma p210s_div3 (R K c Y : ℝ) (hK : 0 < K) (hc : 0 ≤ c) (hY0 : 0 ≤ Y) (hY : Y ≤ 4 * K * c)
    (hR : R * (4 * K) ^ 3 ≤ Y ^ 3) : R ≤ c ^ 3 := by
  have h1 : Y ^ 3 ≤ (4 * K * c) ^ 3 := pow_le_pow_left₀ hY0 hY 3
  have : R * (4 * K) ^ 3 ≤ c ^ 3 * (4 * K) ^ 3 := by
    have e : (4 * K * c) ^ 3 = c ^ 3 * (4 * K) ^ 3 := by ring
    linarith
  exact le_of_mul_le_mul_right this (by positivity)

/-- Dyadic pigeonhole: among at least `y ^ v` primes below `y ^ u`, one block `(2 ^ k, 2 ^ (k+1)]`
of those above `y ^ v / 2` holds at least `y ^ v / (4 K)` of them. -/
private lemma p210s_pigeon (y u v : ℝ) (hy0 : 0 < y) (Sfin : Finset ℕ)
    (hSmem : ∀ q ∈ Sfin, q.Prime ∧ (q : ℝ) < y ^ u) (hcard : y ^ v ≤ (Sfin.card : ℝ))
    (hyv8 : 8 ≤ y ^ v) :
    ∃ k : ℕ, ∃ P : Finset ℕ, P ⊆ Sfin ∧
      (∀ p ∈ P, y ^ v / 2 < (p : ℝ) ∧ (2 : ℝ) ^ k < (p : ℝ) ∧ (p : ℝ) ≤ (2 : ℝ) ^ (k + 1)) ∧
      y ^ v ≤ 4 * ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1) * (P.card : ℝ) := by
  classical
  -- discard small primes
  set S' : Finset ℕ := Sfin.filter (fun q => y ^ v / 2 < (q : ℝ)) with hS'
  have hS'card : y ^ v / 4 ≤ (S'.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Sfin) (fun q : ℕ => y ^ v / 2 < (q : ℝ))
    have hsub : Sfin.filter (fun q : ℕ => ¬ (y ^ v / 2 < (q : ℝ))) ⊆ Finset.range (⌊y ^ v / 2⌋₊ + 1) := by
      intro q hq
      have := (Finset.mem_filter.1 hq).2
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (not_lt.1 this)
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_range] at h3
    have h4 : (⌊y ^ v / 2⌋₊ : ℝ) ≤ y ^ v / 2 := Nat.floor_le (by positivity)
    have h5 : ((Sfin.filter (fun q : ℕ => ¬ (y ^ v / 2 < (q : ℝ)))).card : ℝ) ≤ ⌊y ^ v / 2⌋₊ + 1 := by
      exact_mod_cast h3
    have h6 : (S'.card : ℝ) + ((Sfin.filter (fun q : ℕ => ¬ (y ^ v / 2 < (q : ℝ)))).card : ℝ) = Sfin.card := by
      exact_mod_cast h
    linarith
  -- dyadic pigeonhole
  set K : ℕ := ⌈u * Real.logb 2 y⌉₊ + 1 with hK
  have hKpos : 0 < K := Nat.succ_pos _
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hpow : y ^ u ≤ (2 : ℝ) ^ K := by
    have a : u * Real.logb 2 y ≤ (⌈u * Real.logb 2 y⌉₊ : ℝ) := Nat.le_ceil _
    have b : (2 : ℝ) ^ (u * Real.logb 2 y) ≤ (2 : ℝ) ^ ((⌈u * Real.logb 2 y⌉₊ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) a
    have c : (2 : ℝ) ^ (u * Real.logb 2 y) = y ^ u := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy0]
    have d : (2 : ℝ) ^ ((⌈u * Real.logb 2 y⌉₊ : ℝ)) ≤ (2 : ℝ) ^ K := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hK]; push_cast; linarith)
    linarith
  have hS'mem : ∀ q ∈ S', q ∈ Sfin ∧ y ^ v / 2 < (q : ℝ) := fun q hq => Finset.mem_filter.1 hq
  have hqge : ∀ q ∈ S', 4 < q := by
    intro q hq
    have := (hS'mem q hq).2
    have : (4 : ℝ) < q := by linarith
    exact_mod_cast this
  have hmaps : ∀ q ∈ S', Nat.log 2 (q - 1) ∈ Finset.range K := by
    intro q hq
    rw [Finset.mem_range]
    have hq4 := hqge q hq
    have hqu := (hSmem q (hS'mem q hq).1).2
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    have : ((q - 1 : ℕ) : ℝ) < (2 : ℝ) ^ K := by
      have : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
      linarith
    exact_mod_cast this
  obtain ⟨k, hk, hfib⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := fun q => Nat.log 2 (q - 1)) (s := S') (t := Finset.range K) (w := fun _ => (1 : ℝ))
    (b := (S'.card : ℝ) / K) hmaps ⟨0, Finset.mem_range.2 hKpos⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [mul_div_cancel₀ _ hKr.ne'])
  set P : Finset ℕ := S'.filter (fun q => Nat.log 2 (q - 1) = k) with hP
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
  have hPcard : y ^ v ≤ 4 * (K : ℝ) * (P.card : ℝ) := by
    have : (S'.card : ℝ) ≤ K * P.card := by
      have := (div_le_iff₀ hKr).1 hfib
      linarith
    nlinarith
  have hPmem : ∀ p ∈ P, p ∈ S' ∧ Nat.log 2 (p - 1) = k := fun p hp => Finset.mem_filter.1 hp
  refine ⟨k, P, fun p hp => (hS'mem p (hPmem p hp).1).1, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpS, hpk⟩ := hPmem p hp
    have hp4 := hqge p hpS
    have a : 2 ^ k ≤ p - 1 := by
      rw [← hpk]; exact Nat.pow_log_le_self 2 (by omega)
    have b : p - 1 < 2 ^ (k + 1) := by
      rw [← hpk]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have a' : ((2 ^ k : ℕ) : ℝ) < p := by
      have : 2 ^ k < p := by omega
      exact_mod_cast this
    have b' : (p : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have : p ≤ 2 ^ (k + 1) := by omega
      exact_mod_cast this
    push_cast at a' b'
    exact ⟨(hS'mem p hpS).2, a', b'⟩
  · have hKc : ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1) = (K : ℝ) := by rw [hK]; push_cast; ring
    rw [hKc]; exact hPcard

end HigherCarmichael

open HigherCarmichael in
theorem _root_.P2MRelease.sol_HigherCarmichael_howe_assumption_corollary (hGRH : ABCarmichael.GRHStatement) (u v : ℝ) (hv : 1 < v)
    (hvu : v < u) (h1 : 1 / 2 < v / u - 1 / v) (h2 : 2 < 3 * v / u - 1 / v)
    (hA : ∀ᶠ y : ℝ in atTop, y ^ v ≤
      ({q : ℕ | q.Prime ∧ (q : ℝ) < y ^ u ∧
        ∀ ℓ ∈ ((q ^ 2 - 1) * (q ^ 2 + q + 1) : ℕ).primeFactors, (ℓ : ℝ) ≤ y}.ncard : ℝ)) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ IsRigidCarmichael 3 n := by
  classical
  obtain ⟨η, hη, hasy⟩ := HigherCarmichael.p210s_asymptotics u v hv hvu h1 h2
  obtain ⟨X₀, hX₀⟩ := HigherCarmichael.howe_construction_grh hGRH η hη
  intro N
  have hu : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hyv : ∀ᶠ y : ℝ in atTop, max (max 8 (2 * X₀)) (2 * N + 6) ≤ y ^ v :=
    (tendsto_rpow_atTop hv0).eventually_ge_atTop _
  have hyv1 : ∀ᶠ y : ℝ in atTop, 3 ≤ y ^ (v - 1) :=
    (tendsto_rpow_atTop (sub_pos.2 hv)).eventually_ge_atTop _
  obtain ⟨y, hyA, hyasy, hyv, hyv1, hy1⟩ :=
    (hA.and (hasy.and (hyv.and (hyv1.and (eventually_ge_atTop (1 : ℝ)))))).exists
  have hy0 : 0 < y := by linarith
  have hyv8 : 8 ≤ y ^ v := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hyv
  have hyvX : 2 * X₀ ≤ y ^ v := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hyv
  have hyvN : 2 * (N : ℝ) + 6 ≤ y ^ v := le_trans (le_max_right _ _) hyv
  have hyvy : 3 * y ≤ y ^ v := by
    have : y ^ v = y ^ (v - 1) * y := by
      rw [Real.rpow_sub_one hy0.ne']; field_simp
    rw [this]; nlinarith
  -- the finite set of smooth primes
  set Nf : ℕ → ℕ := fun q => (q ^ 2 - 1) * (q ^ 2 + q + 1) with hNf
  set Sfin : Finset ℕ := (Finset.range ⌈y ^ u⌉₊).filter (fun q => q.Prime ∧ (q : ℝ) < y ^ u ∧
    ∀ ℓ ∈ (Nf q).primeFactors, (ℓ : ℝ) ≤ y) with hSfin
  have hSset : {q : ℕ | q.Prime ∧ (q : ℝ) < y ^ u ∧
        ∀ ℓ ∈ ((q ^ 2 - 1) * (q ^ 2 + q + 1) : ℕ).primeFactors, (ℓ : ℝ) ≤ y} = ↑Sfin := by
    ext q
    simp only [Set.mem_setOf_eq, hSfin, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨Nat.lt_ceil.2 b, a, b, c⟩
    · rintro ⟨_, a, b, c⟩; exact ⟨a, b, c⟩
  have hSmem : ∀ q ∈ Sfin, q.Prime ∧ (q : ℝ) < y ^ u ∧ ∀ ℓ ∈ (Nf q).primeFactors, (ℓ : ℝ) ≤ y := by
    intro q hq
    exact (Finset.mem_filter.1 hq).2
  have hcard : y ^ v ≤ (Sfin.card : ℝ) := by
    rw [hSset, Set.ncard_coe_finset] at hyA; exact hyA
  obtain ⟨hL0, hLdvd, hLnd, hLlog⟩ := p210s_L_facts y u hy1 hu Sfin hSmem
  set L : ℕ := Sfin.lcm Nf with hL

  obtain ⟨k, P, hPsub, hPb, hPcard⟩ := p210s_pigeon y u v hy0 Sfin
    (fun q hq => ⟨(hSmem q hq).1, (hSmem q hq).2.1⟩) hcard hyv8
  set K : ℕ := ⌈u * Real.logb 2 y⌉₊ + 1 with hK
  have hKc : ((⌈u * Real.logb 2 y⌉₊ : ℝ) + 1) = (K : ℝ) := by rw [hK]; push_cast; ring
  have hKpos : 0 < K := Nat.succ_pos _
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  rw [hKc] at hPcard
  have hPpos : 0 < (P.card : ℝ) := by
    by_contra hnot
    have h0 : (P.card : ℝ) ≤ 0 := not_lt.1 hnot
    have : 4 * (K : ℝ) * P.card ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    linarith
  obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by exact_mod_cast hPpos)
  set x : ℝ := (2 : ℝ) ^ (k + 1) with hx
  have hPbounds : ∀ p ∈ P, x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x := by
    intro p hp
    obtain ⟨-, h1', h2'⟩ := hPb p hp
    refine ⟨?_, h2'⟩
    rw [hx, pow_succ]; linarith
  obtain ⟨hp0a, hp0b⟩ := hPbounds p0 hp0
  have hp0Sf := hPsub hp0
  have hp0big := (hPb p0 hp0).1
  have hp0u := (hSmem p0 hp0Sf).2.1
  have hp04 : (4 : ℝ) < p0 := by linarith
  have hxu : x ≤ 2 * y ^ u := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxX : X₀ ≤ x := by linarith
  have hLp : p0 - 1 ∣ L := by
    have := hLdvd p0 hp0Sf 1 le_rfl (by norm_num)
    simpa using this
  have hLge : p0 - 1 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hLp
  have hp0N : (N : ℝ) + 3 ≤ p0 := by linarith
  have hp0N' : N + 3 ≤ p0 := by exact_mod_cast hp0N
  have hL2 : 2 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hPHowe : ∀ p ∈ P, InHoweP 3 L p ∧ x / 2 < (p : ℝ) ∧ (p : ℝ) ≤ x := by
    intro p hp
    have hpSf := hPsub hp
    have hpbig := (hPb p hp).1
    refine ⟨⟨(hSmem p hpSf).1, hLnd p (hSmem p hpSf).1 (by linarith), fun r hr1 hr3 =>
      hLdvd p hpSf r hr1 hr3⟩, hPbounds p hp⟩
  -- the two inequalities
  obtain ⟨hA1, hB1⟩ := hyasy
  rw [hKc] at hA1 hB1
  have hlogL0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hLr
  have hlogLx : Real.log ((L : ℝ) * x) ≤
      (y + 1) * (Real.log 3 + 4 * u * Real.log y) + Real.log (2 * y ^ u) := by
    rw [Real.log_mul (by linarith) hx0.ne']
    have := Real.log_le_log hx0 hxu
    linarith
  have hlogLx0 : 0 ≤ Real.log ((L : ℝ) * x) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hLr hx1)
  have hxpow : x ^ (1 / 2 + η) ≤ (2 * y ^ u) ^ (1 / 2 + η) :=
    Real.rpow_le_rpow hx0.le hxu (by positivity)
  have hxpow2 : x ^ (2 + η) ≤ (2 * y ^ u) ^ (2 + η) :=
    Real.rpow_le_rpow hx0.le hxu (by positivity)
  have hc1 : x ^ (1 / 2 + η) * Real.log ((L : ℝ) * x) ≤ (P.card : ℝ) := by
    have q1 := mul_le_mul hxpow hlogLx hlogLx0 (by positivity)
    have := p210s_div1 _ (K : ℝ) (P.card : ℝ) (y ^ v) hKr hPcard hA1
    linarith
  have hc2 : x ^ (2 + η) * Real.log (L : ℝ) ≤ (P.card : ℝ) ^ 3 := by
    have q1 := mul_le_mul hxpow2 hLlog hlogL0 (by positivity)
    have h3 : y ^ (3 * v) = (y ^ v) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num; ring_nf
    rw [h3] at hB1
    have := p210s_div3 _ (K : ℝ) (P.card : ℝ) (y ^ v) hKr hPpos.le (by positivity) hPcard hB1
    linarith
  obtain ⟨n, hC, hcard2, -⟩ := hX₀ 3 (by norm_num) x hxX L hL2 P hPHowe hc1 hc2
  have hnp : ¬ n.Prime := by
    intro hpn
    rw [hpn.primeFactors, Finset.card_singleton] at hcard2
    omega
  refine ⟨n, ?_, HigherCarmichael.howe_construction 3 L n (by norm_num) (by omega) hC hnp⟩
  obtain ⟨-, hn1, hmod, -⟩ := hC
  have hn : n % L = 1 := by
    rw [hmod]; exact Nat.mod_eq_of_lt (by omega)
  have hdm := Nat.div_add_mod n L
  rcases Nat.eq_zero_or_pos (n / L) with h0 | hpos
  · rw [h0] at hdm; omega
  · have hLN : N + 2 ≤ L := by omega
    have : L ≤ L * (n / L) := Nat.le_mul_of_pos_right _ hpos
    omega
