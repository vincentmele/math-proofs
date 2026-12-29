/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.count_of_supply`, Prove2Me theorem 6bcb867b-3ef4-5ed9-a1a8-d74d5ff10240
  https://prove2.me/theorems/6bcb867b-3ef4-5ed9-a1a8-d74d5ff10240
Submission 1fbc1f88-1472-4d15-a9e4-8f260eb5ac67 by vincentmele,
  submitted 2026-12-23 06:22 UTC, accepted 2026-12-23 06:23 UTC.
Statement by vincentmele, published 2026-12-22 20:42 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 06:23 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_count_of_supply`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Theorems.Thm_ABCarmichael_counting_proposition
open Real Filter
open scoped Topology

namespace ABCarmichael

private lemma p186_sub (a b m : ℤ) (hm : m ≠ 0) (B : ℕ) (hbB : b.natAbs ≤ B) (hmB : m.natAbs ≤ B) (T : ℝ) :
    ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ 2 ≤ n.primeFactors.card ∧
        ∀ p ∈ n.primeFactors, (B : ℝ) < p ∧ Int.gcd (((1 : ℕ) : ℤ) * p - a) (b * 1) = 1 ∧
          ((Nat.lcm 1 (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ 1 * n - b}.ncard) ≤
    ({n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n m.natAbs ∧ (n : ℝ) ≤ T}.ncard) := by
  apply Set.ncard_le_ncard
  · rintro n ⟨hsq, hT, hcard, hall⟩
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hpn' : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
    have hBp : B < p := by exact_mod_cast (hall p hp).1
    have h2 := hpp.two_le
    refine ⟨⟨by omega, ?_, hsq, ?_, ?_⟩, ?_, hT⟩
    · intro hpr
      rw [hpr.primeFactors] at hcard
      simp at hcard
    · intro h
      have : b.natAbs = n := by rw [← h]; simp
      omega
    · intro q hq
      have h := (hall q hq).2.2
      rw [Nat.lcm_one_left] at h
      have h' := Int.natAbs_dvd.mp h
      simpa using h'
    · apply Nat.coprime_of_dvd
      intro ℓ hℓ hℓn hℓm
      have hℓmem : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩
      have hBl : B < ℓ := by exact_mod_cast (hall ℓ hℓmem).1
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hℓm
      omega
  · refine (Set.finite_Iic ⌈T⌉₊).subset ?_
    rintro n ⟨_, _, hn⟩
    exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil T))

private lemma p186_count_both (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1 / 2) (hS : Supply 1 a b.natAbs α) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ countCoprime a b T ∧
      T ^ (1 - α - ε) ≤ countPrimeTo a b (2 * a * b) T := by
  have h2ab : (2 * a * b) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  have hB1 : 1 ≤ (2 * a * b).natAbs := Int.natAbs_pos.mpr h2ab
  have hbB : b.natAbs ≤ (2 * a * b).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr h2ab) (Int.natAbs_dvd_natAbs.mpr ⟨2 * a, by ring⟩)
  have := counting_proposition hGRH 1 le_rfl a b 1 ha hb one_ne_zero 1 le_rfl
    (Nat.coprime_one_left _) (((2 * a * b).natAbs : ℕ) : ℝ) (by exact_mod_cast hB1) α h0 h1
    (by simpa using hS) ε hε
  filter_upwards [this] with T hT
  constructor
  · exact hT.trans (Nat.cast_le.mpr (p186_sub a b b hb _ hbB hbB T))
  · exact hT.trans (Nat.cast_le.mpr (p186_sub a b (2 * a * b) h2ab _ hbB le_rfl T))

private lemma p186_one_le (T : ℝ) (e f : ℝ) (hef : e ≤ f) (hT : 1 ≤ T) : T ^ e ≤ T ^ f :=
  Real.rpow_le_rpow_of_exponent_le hT hef

private lemma p186_lich_lt : lichtmanExp < 3 / 10 := by
  have hs : (8 : ℝ) / 5 < Real.sqrt (Real.exp 1) := by
    apply Real.lt_sqrt_of_sq_lt
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  unfold lichtmanExp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

private lemma p186_lich_pos : 0 < lichtmanExp := by
  unfold lichtmanExp; positivity

private theorem p186_count_of_supply_main (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ α : ℝ, 0 < α → α < 1 / 2 → Supply 1 a b.natAbs α →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - α - ε) ≤ countCoprime a b T) ∧
    ((∀ α : ℝ, 0 < α → α < 1 → Supply 1 a b.natAbs α) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, T ^ (1 - ε) ≤ countCoprime a b T) := by
  refine ⟨fun α h0 h1 hS ε hε => ?_, fun hS ε hε => ?_⟩
  · filter_upwards [p186_count_both hGRH a b ha hb α h0 h1 hS ε hε] with T hT using hT.1
  · set α := min (ε / 2) (1 / 4) with hα
    have h0 : 0 < α := lt_min (by linarith) (by norm_num)
    have h1 : α < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have h2 : α ≤ ε / 2 := min_le_left _ _
    have hS' := hS α h0 (by linarith)
    filter_upwards [p186_count_both hGRH a b ha hb α h0 h1 hS' (ε / 2) (by linarith),
      eventually_ge_atTop (1 : ℝ)] with T hT hT1
    exact (p186_one_le T _ _ (by linarith) hT1).trans hT.1

end ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_count_of_supply (hGRH : ABCarmichael.GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ α : ℝ, 0 < α → α < 1 / 2 → ABCarmichael.Supply 1 a b.natAbs α →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop, T ^ (1 - α - ε) ≤ ABCarmichael.countCoprime a b T) ∧
    ((∀ α : ℝ, 0 < α → α < 1 → ABCarmichael.Supply 1 a b.natAbs α) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in Filter.atTop, T ^ (1 - ε) ≤ ABCarmichael.countCoprime a b T) :=
  ABCarmichael.p186_count_of_supply_main hGRH a b ha hb
