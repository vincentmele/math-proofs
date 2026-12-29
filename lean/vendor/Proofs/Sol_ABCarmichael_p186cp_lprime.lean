/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186cp_lprime`, Prove2Me theorem f20b228e-4097-51ba-b159-930f84624ef8
  https://prove2.me/theorems/f20b228e-4097-51ba-b159-930f84624ef8
Submission 08165465-fdff-4529-b051-24b72c150c84 by vincentmele,
  submitted 2026-12-23 04:54 UTC, accepted 2026-12-23 04:55 UTC.
Statement by vincentmele, published 2026-12-23 04:46 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 04:55 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186cp_lprime`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186_lprime (c : ℕ) (a : ℤ) (w M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀w : Nat.Coprime M₀ w)
    (P : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hP : ∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * p - a).natAbs w)
    (hq : ∀ j, ((c : ℤ) * qs j - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * qs j - a).natAbs w)
    (L L' : ℕ) (hL : L = P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs))
    (hL' : L' = Nat.lcm (Nat.lcm M₀ L)
      ((Finset.univ : Finset (Fin k)).lcm (fun j => ((c : ℤ) * qs j - a).natAbs))) :
    0 < L' ∧ Nat.Coprime L' w ∧ M₀ ∣ L' ∧
    (∀ p ∈ P, ((c : ℤ) * p - a) ∣ (L' : ℤ)) ∧ (∀ j, ((c : ℤ) * qs j - a) ∣ (L' : ℤ)) ∧
    L' ≤ M₀ * L * ∏ j, ((c : ℤ) * qs j - a).natAbs ∧
    (∀ r : ℕ, r.Prime → ¬ r ∣ M₀ → ¬ r ∣ L → (∀ j, ¬ r ∣ ((c : ℤ) * qs j - a).natAbs) →
      Nat.Coprime r L') := by
  classical
  set Q := (Finset.univ : Finset (Fin k)).lcm (fun j => ((c : ℤ) * qs j - a).natAbs) with hQ
  have hL0 : L ≠ 0 := by
    rw [hL, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨p, hp, hp0⟩
    exact (hP p hp).1 (Int.natAbs_eq_zero.1 hp0)
  have hQ0 : Q ≠ 0 := by
    rw [hQ, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨j, _, hj0⟩
    exact (hq j).1 (Int.natAbs_eq_zero.1 hj0)
  have hM0 : M₀ ≠ 0 := by omega
  have hLdvd : L ∣ ∏ p ∈ P, ((c : ℤ) * p - a).natAbs := by
    rw [hL]; exact Finset.lcm_dvd_prod _ _
  have hQdvd : Q ∣ ∏ j, ((c : ℤ) * qs j - a).natAbs := by
    rw [hQ]; exact Finset.lcm_dvd_prod _ _
  have hL'dvd : L' ∣ M₀ * L * ∏ j, ((c : ℤ) * qs j - a).natAbs := by
    rw [hL']
    have h1 : Nat.lcm M₀ L ∣ M₀ * L := Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
    have h2 : Nat.lcm (Nat.lcm M₀ L) Q ∣ (M₀ * L) * ∏ j, ((c : ℤ) * qs j - a).natAbs :=
      Nat.lcm_dvd (h1.trans (Nat.dvd_mul_right _ _)) (hQdvd.trans (Nat.dvd_mul_left _ _))
    exact h2
  have hprodpos : 0 < M₀ * L * ∏ j, ((c : ℤ) * qs j - a).natAbs := by
    apply Nat.pos_of_ne_zero
    apply mul_ne_zero (mul_ne_zero hM0 hL0)
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact Int.natAbs_ne_zero.2 (hq j).1
  have hL'0 : 0 < L' := by
    rw [hL']
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.lcm_ne_zero hM0 hL0) hQ0)
  have hLw : Nat.Coprime L w :=
    Nat.Coprime.coprime_dvd_left hLdvd (Nat.Coprime.prod_left (fun p hp => (hP p hp).2))
  have hQw : Nat.Coprime Q w :=
    Nat.Coprime.coprime_dvd_left hQdvd (Nat.Coprime.prod_left (fun j _ => (hq j).2))
  have hdvdL : L ∣ L' := by
    rw [hL']; exact (Nat.dvd_lcm_right M₀ L).trans (Nat.dvd_lcm_left _ _)
  have hdvdQ : Q ∣ L' := by
    rw [hL']; exact Nat.dvd_lcm_right _ _
  refine ⟨hL'0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.Coprime.coprime_dvd_left hL'dvd
      (Nat.Coprime.mul (Nat.Coprime.mul hM₀w hLw)
        (Nat.Coprime.prod_left (fun j _ => (hq j).2)))
  · rw [hL']; exact (Nat.dvd_lcm_left M₀ L).trans (Nat.dvd_lcm_left _ _)
  · intro p hp
    have h1 : ((c : ℤ) * p - a).natAbs ∣ L := by
      rw [hL]; exact Finset.dvd_lcm hp
    exact Int.natAbs_dvd_natAbs.1 (by simpa using h1.trans hdvdL)
  · intro j
    have h1 : ((c : ℤ) * qs j - a).natAbs ∣ Q := by
      rw [hQ]; exact Finset.dvd_lcm (Finset.mem_univ j)
    exact Int.natAbs_dvd_natAbs.1 (by simpa using h1.trans hdvdQ)
  · exact Nat.le_of_dvd hprodpos hL'dvd
  · intro r hr hM hLr hQr
    rw [Nat.Prime.coprime_iff_not_dvd hr]
    intro hd
    have h1 := hd.trans hL'dvd
    rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | h3
      · exact hM h3
      · exact hLr h3
    · obtain ⟨j, _, hj⟩ := (Prime.dvd_finset_prod_iff hr.prime _).1 h2
      exact hQr j hj

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186cp_lprime (c : ℕ) (a : ℤ) (w M₀ : ℕ) (hM₀ : 1 ≤ M₀) (hM₀w : Nat.Coprime M₀ w)
    (P : Finset ℕ) {k : ℕ} (qs : Fin k → ℕ)
    (hP : ∀ p ∈ P, ((c : ℤ) * p - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * p - a).natAbs w)
    (hq : ∀ j, ((c : ℤ) * qs j - a) ≠ 0 ∧ Nat.Coprime ((c : ℤ) * qs j - a).natAbs w)
    (L L' : ℕ) (hL : L = P.lcm (fun p : ℕ => ((c : ℤ) * p - a).natAbs))
    (hL' : L' = Nat.lcm (Nat.lcm M₀ L)
      ((Finset.univ : Finset (Fin k)).lcm (fun j => ((c : ℤ) * qs j - a).natAbs))) :
    0 < L' ∧ Nat.Coprime L' w ∧ M₀ ∣ L' ∧
    (∀ p ∈ P, ((c : ℤ) * p - a) ∣ (L' : ℤ)) ∧ (∀ j, ((c : ℤ) * qs j - a) ∣ (L' : ℤ)) ∧
    L' ≤ M₀ * L * ∏ j, ((c : ℤ) * qs j - a).natAbs ∧
    (∀ r : ℕ, r.Prime → ¬ r ∣ M₀ → ¬ r ∣ L → (∀ j, ¬ r ∣ ((c : ℤ) * qs j - a).natAbs) →
      Nat.Coprime r L') :=
  p186_lprime c a w M₀ hM₀ hM₀w P qs hP hq L L' hL hL'
