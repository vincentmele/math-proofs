/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichaelOmega.p217b_member`, Prove2Me theorem 3a539aa9-9023-597f-ab46-54174d2d7e5c
  https://prove2.me/theorems/3a539aa9-9023-597f-ab46-54174d2d7e5c
Submission 8da1ecb0-fc0e-4053-b114-8f2adcf06ecd by vincentmele,
  submitted 2026-12-25 04:40 UTC, accepted 2026-12-25 04:40 UTC.
Statement by vincentmele, published 2026-12-25 04:35 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-25 04:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichaelOmega_p217b_member`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_ABCarmichaelOmega
open ABCarmichael

namespace ABCarmichaelOmega

private theorem p217b_member_main (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) (R : ℕ) (hR : 2 ≤ R)
    (hx : (((2 * a * b).natAbs : ℕ) : ℝ) < Real.sqrt x) (n : ℕ)
    (hn : n ∈ exactOmegaSet 1 a b 1 1 x R) :
    IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = R ∧
      (n : ℝ) ≤ x ^ R := by
  obtain ⟨hsq, hcard, hall⟩ := hn
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hbig : ∀ p ∈ n.primeFactors, (2 * a * b).natAbs < p := fun p hp => by
    have := hx.trans (hall p hp).1
    exact_mod_cast this
  have h2ab : (2 * a * b).natAbs ≠ 0 := by
    apply Int.natAbs_ne_zero.2
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  have hbab : b.natAbs ≤ (2 * a * b).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 (mul_ne_zero two_ne_zero ha))
  have hne : n.primeFactors.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₀n : p₀ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp₀)
  have hp₀b := hbig p₀ hp₀
  refine ⟨⟨?_, ?_, hsq, ?_, ?_⟩, ?_, hcard, ?_⟩
  · by_contra h
    have : n = 1 := by omega
    subst this
    simp at hcard
    omega
  · intro hp
    rw [Nat.Prime.primeFactors hp] at hcard
    simp at hcard
    omega
  · intro h
    have : (n : ℤ) ≤ b.natAbs := by omega
    omega
  · intro p hp
    obtain ⟨_, _, _, hdvd⟩ := hall p hp
    have h1 : (((Nat.lcm 1 (((1 : ℕ) : ℤ) * p - a).natAbs : ℕ)) : ℤ) ∣ (1 : ℤ) * n - b := hdvd
    rw [Nat.lcm_one_left, Int.natAbs_dvd] at h1
    simpa using h1
  · apply Nat.coprime_of_dvd
    intro k hk hkn hk2
    have hkmem : k ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hk, hkn, hn0⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h2ab) hk2
    have := hbig k hkmem
    omega
  · have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have h2 : ∏ p ∈ n.primeFactors, (p : ℝ) ≤ ∏ _p ∈ n.primeFactors, x :=
      Finset.prod_le_prod (fun p _ => Nat.cast_nonneg p) (fun p hp => (hall p hp).2.1)
    rw [Finset.prod_const, hcard] at h2
    linarith

end ABCarmichaelOmega

theorem _root_.P2MRelease.sol_ABCarmichaelOmega_p217b_member (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (x : ℝ) (R : ℕ) (hR : 2 ≤ R)
    (hx : (((2 * a * b).natAbs : ℕ) : ℝ) < Real.sqrt x) (n : ℕ)
    (hn : n ∈ ABCarmichaelOmega.exactOmegaSet 1 a b 1 1 x R) :
    IsABCarmichael a b n ∧ Nat.Coprime n (2 * a * b).natAbs ∧ n.primeFactors.card = R ∧
      (n : ℝ) ≤ x ^ R :=
  ABCarmichaelOmega.p217b_member_main a b ha hb x R hR hx n hn
