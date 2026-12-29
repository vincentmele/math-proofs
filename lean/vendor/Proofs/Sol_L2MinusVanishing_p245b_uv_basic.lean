/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.p245b_uv_basic`, Prove2Me theorem b7980244-d0a5-5b61-8cd4-978bda4bb8fd
  https://prove2.me/theorems/b7980244-d0a5-5b61-8cd4-978bda4bb8fd
Submission 580712c5-15d3-4764-9e7d-b0445f801570 by vincentmele,
  submitted 2026-12-27 01:52 UTC, accepted 2026-12-27 01:54 UTC.
Statement by vincentmele, published 2026-12-27 01:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 01:54 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_p245b_uv_basic`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing

open L2MinusVanishing

namespace P245BUV

private lemma odd_facts {n p : ℕ} (hn : Odd n) (hn1 : 1 < n) (hp : p.Prime) (hpn : p ∣ n) :
    Odd p ∧ 3 ≤ p := by
  have hpo : Odd p := hn.of_dvd_nat hpn
  have h2 := hp.two_le
  refine ⟨hpo, ?_⟩
  obtain ⟨k, hk⟩ := hpo
  omega

private lemma two_dvd_sub1 {n : ℕ} (hn : Odd n) : 2 ∣ n - 1 := by
  obtain ⟨k, hk⟩ := hn
  omega

private lemma two_dvd_sq_sub1 {n : ℕ} (hn : Odd n) : 2 ∣ n ^ 2 - 1 := by
  have h1 : 2 ∣ n - 1 := two_dvd_sub1 hn
  exact h1.trans (Nat.sub_one_dvd_pow_sub_one n 2)

end P245BUV

theorem _root_.P2MRelease.sol_L2MinusVanishing_p245b_uv_basic (n p : ℕ) (hn : IsOddComposite n) (hp : p.Prime) (hpn : p ∣ n) :
    2 * uP n p = (AP n p : ℤ) - aP n p ∧ 2 * vP n p = (GP n p : ℤ) - aP n p ∧
      0 ≤ uP n p ∧ 0 ≤ vP n p := by
  obtain ⟨hno, hn1, -⟩ := hn
  obtain ⟨hpo, hp3⟩ := P245BUV.odd_facts hno hn1 hp hpn
  have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hno; omega
  have h2n1 : 2 ∣ n - 1 := P245BUV.two_dvd_sub1 hno
  have h2p1 : 2 ∣ p - 1 := P245BUV.two_dvd_sub1 hpo
  have h2n2 : 2 ∣ n ^ 2 - 1 := P245BUV.two_dvd_sq_sub1 hno
  have h2p2 : 2 ∣ p ^ 2 - 1 := P245BUV.two_dvd_sq_sub1 hpo
  have hdiff : (2 : ℤ) ∣ ((n : ℤ) - p) := by
    obtain ⟨k, hk⟩ := hno; obtain ⟨j, hj⟩ := hpo
    exact ⟨k - j, by omega⟩
  have hdiffN : 2 ∣ ((n : ℤ) - p).natAbs := Int.natCast_dvd.mp (by exact_mod_cast hdiff)
  have hnsq : 0 < n ^ 2 - 1 := by
    have : 1 < n ^ 2 := by nlinarith
    omega
  have hpsq : 0 < p ^ 2 - 1 := by
    have : 1 < p ^ 2 := by nlinarith
    omega
  have hn1pos : 0 < n - 1 := by omega
  have hp1pos : 0 < p - 1 := by omega
  -- a_p divides A_p and G_p
  have ha_n : aP n p ∣ n - 1 := Nat.gcd_dvd_left _ _
  have ha_p : aP n p ∣ p - 1 := Nat.gcd_dvd_right _ _
  have ha_n2 : aP n p ∣ n ^ 2 - 1 := ha_n.trans (Nat.sub_one_dvd_pow_sub_one n 2)
  have ha_p2 : aP n p ∣ p ^ 2 - 1 := ha_p.trans (Nat.sub_one_dvd_pow_sub_one p 2)
  have ha_d : aP n p ∣ ((n : ℤ) - p).natAbs := by
    have h1 : ((aP n p : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr ha_n
    have h2 : ((aP n p : ℕ) : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr ha_p
    have h3 := dvd_sub h1 h2
    have h4 : ((n - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) = (n : ℤ) - p := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ p)]; ring
    rw [h4] at h3
    exact Int.natCast_dvd.mp h3
  have hAdvd : aP n p ∣ AP n p := Nat.dvd_gcd ha_n2 ha_p
  have hGdvd : aP n p ∣ GP n p := Nat.dvd_gcd (Nat.dvd_gcd ha_n2 ha_p2) ha_d
  have hApos : 0 < AP n p := Nat.gcd_pos_of_pos_right _ hp1pos
  have hGpos : 0 < GP n p := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hnsq)
  have hale : aP n p ≤ AP n p := Nat.le_of_dvd hApos hAdvd
  have hgle : aP n p ≤ GP n p := Nat.le_of_dvd hGpos hGdvd
  have h2a : 2 ∣ aP n p := Nat.dvd_gcd h2n1 h2p1
  have h2A : 2 ∣ AP n p := Nat.dvd_gcd h2n2 h2p1
  have h2G : 2 ∣ GP n p := Nat.dvd_gcd (Nat.dvd_gcd h2n2 h2p2) hdiffN
  have hA2 : (2 : ℤ) ∣ (AP n p : ℤ) - aP n p :=
    dvd_sub (by exact_mod_cast h2A) (by exact_mod_cast h2a)
  have hG2 : (2 : ℤ) ∣ (GP n p : ℤ) - aP n p :=
    dvd_sub (by exact_mod_cast h2G) (by exact_mod_cast h2a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold uP; exact Int.mul_ediv_cancel' hA2
  · unfold vP; exact Int.mul_ediv_cancel' hG2
  · unfold uP; apply Int.ediv_nonneg _ (by norm_num); omega
  · unfold vP; apply Int.ediv_nonneg _ (by norm_num); omega
