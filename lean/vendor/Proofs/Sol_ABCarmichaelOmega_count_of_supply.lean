/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.count_of_supply`, Prove2Me theorem 8dcbd8a3-d38a-5635-97b8-def682dbd59b
  https://prove2.me/theorems/8dcbd8a3-d38a-5635-97b8-def682dbd59b
Submission d9df5f25-3609-414b-af4d-ffbb77373c3e by vincentmele,
  submitted 2026-12-25 01:11 UTC, accepted 2026-12-25 01:11 UTC.
Statement by vincentmele, published 2026-12-25 00:28 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 01:11 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_count_of_supply`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
import Theorems.Thm_ABCarmichaelOmega_counting_proposition_exact
open ABCarmichael

namespace ABCarmichaelOmega

private lemma p212f_cos_sub (a b : ℤ) (B : ℕ) (hbB : b.natAbs ≤ B) (hB : (2 * a * b).natAbs ≤ B) (h2ab : 2 * a * b ≠ 0)
    (R : ℕ) (hR : 2 ≤ R) (T : ℝ) :
    ({n : ℕ | Squarefree n ∧ (n : ℝ) ≤ T ∧ n.primeFactors.card = R ∧
        ∀ p ∈ n.primeFactors, (B : ℝ) < p ∧ Int.gcd (((1 : ℕ) : ℤ) * p - a) (b * 1) = 1 ∧
          ((Nat.lcm 1 (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ) : ℤ) ∣ 1 * n - b} : Set ℕ) ⊆
    {n : ℕ | IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = R ∧ (n : ℝ) ≤ T} := by
  rintro n ⟨hsq, hT, hcard, hall⟩
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hpn' : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
  have hBp : B < p := by exact_mod_cast (hall p hp).1
  have h2 := hpp.two_le
  refine ⟨⟨by omega, ?_, hsq, ?_, ?_⟩, ?_, hcard, hT⟩
  · intro hpr
    rw [hpr.primeFactors] at hcard
    simp at hcard
    omega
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
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h2ab) hℓm
    omega

private theorem p212f_count_of_supply_main (hGRH : GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : Supply 1 a b.natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤ countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R := by
  have h2ab : (2 * a * b) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  have hB1 : 1 ≤ (2 * a * b).natAbs := Int.natAbs_pos.mpr h2ab
  have hbB : b.natAbs ≤ (2 * a * b).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr h2ab) (Int.natAbs_dvd_natAbs.mpr ⟨2 * a, by ring⟩)
  obtain ⟨R₀, hR₀⟩ := counting_proposition_exact hGRH 1 le_rfl a b 1 ha hb one_ne_zero 1 le_rfl
    (Nat.coprime_one_left _) (2 * a * b).natAbs hB1 α hα₀ hα₁ (by simpa using hS) ε hε
  refine ⟨max R₀ 2, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_right _ _) hR
  refine (hR₀ R (le_trans (le_max_left _ _) hR)).trans ?_
  unfold countExact
  refine Nat.cast_le.mpr (Set.ncard_le_ncard (p212f_cos_sub a b _ hbB le_rfl h2ab R hR2 _) ?_)
  refine (Set.finite_Iic ⌈(R : ℝ) ^ ((R : ℝ) / α)⌉₊).subset ?_
  rintro n ⟨_, _, _, hn⟩
  exact (Nat.cast_le (α := ℝ)).mp (hn.trans (Nat.le_ceil _))

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_count_of_supply (hGRH : ABCarmichael.GRHStatement) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hS : ABCarmichael.Supply 1 a b.natAbs α)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) ^ ((1 / α - 1 - ε) * R) ≤
        ABCarmichaelOmega.countExact a b ((R : ℝ) ^ ((R : ℝ) / α)) R :=
  ABCarmichaelOmega.p212f_count_of_supply_main hGRH a b ha hb α hα₀ hα₁ hS ε hε
