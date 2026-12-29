/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `L2MinusVanishing.lemma_6_1_key_step`, Prove2Me theorem 9713b39a-30ff-525f-bd8c-66db8691a954
  https://prove2.me/theorems/9713b39a-30ff-525f-bd8c-66db8691a954
Submission e871cb80-2647-4257-a5de-71cae129a781 by vincentmele,
  submitted 2026-12-27 03:22 UTC, accepted 2026-12-27 03:23 UTC.
Statement by vincentmele, published 2026-12-27 02:50 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-27 03:23 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_L2MinusVanishing_lemma_6_1_key_step`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_L2MinusVanishing
import Definitions.Def_L2MinusVanishingV2
import Theorems.Thm_L2MinusVanishing_lemma_2_2_expansion
import Theorems.Thm_L2MinusVanishing_lemma_2_3_local_factors
import Theorems.Thm_L2MinusVanishing_thm_2_4_criterion

open L2MinusVanishing

namespace P245BKey

private lemma two_pow_dvd_iff {m : ℕ} (hm : m ≠ 0) (k : ℕ) : 2 ^ k ∣ m ↔ k ≤ padicValNat 2 m :=
  padicValNat_dvd_iff_le hm

private lemma pv_eq_one {x : ℕ} (hx : x ≠ 0) (h : x % 4 = 2) : padicValNat 2 x = 1 := by
  have h1 := (two_pow_dvd_iff hx 1).1 (show 2 ∣ x by omega)
  have h2 : ¬ 2 ≤ padicValNat 2 x := fun h' => by
    have := (two_pow_dvd_iff hx 2).2 h'
    have h4 : 4 ∣ x := this
    omega
  omega

private lemma sq_sub_one (n : ℕ) (hn : 1 ≤ n) : n ^ 2 - 1 = (n - 1) * (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (m + 1) ^ 2 = m * (m + 1 + 1) + 1 := by ring
  simp only [Nat.add_sub_cancel]
  omega

end P245BKey

open P245BKey in
theorem _root_.P2MRelease.sol_L2MinusVanishing_lemma_6_1_key_step :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n p : ℕ, 1 < n → ¬ n.Prime → n % 12 = 1 → L2minus n ≠ 0 →
      p ∈ Sprime x (R0 x n) → p ∣ n → ∃ ℓ : ℕ, ℓ.Prime ∧ y1 x < ℓ ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1 := by
  refine ⟨0, fun x _ n p hn1 hnp h12 hL hp hpn => ?_⟩
  have hn : IsOddComposite n := ⟨Nat.odd_iff.2 (by omega), hn1, hnp⟩
  obtain ⟨hpp, hBp, hpT, hp4, hQ⟩ := hp
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hpp, hpn, by omega⟩
  have hcrit := ((thm_2_4_criterion n hn).1 hL).1 p hpf
  obtain ⟨-, hb⟩ := lemma_2_2_expansion n hn
  have hnn := hb p hpf
  have hloc := lemma_2_3_local_factors n p hn hpp hpn
  have hne : n - 1 ≠ 0 := by omega
  have hs : 2 ≤ sval n := (two_pow_dvd_iff hne 2).1 (show 4 ∣ n - 1 by omega)
  have hp2 := hpp.two_le
  have he : padicValNat 2 (p - 1) = 1 := pv_eq_one (by omega) (by omega)
  obtain ⟨ℓ, hℓ, hodd, hd1, hd2⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ n + 1 ∧ ℓ ∣ p ^ 2 - 1 := by
    rcases (show 0 < uP n p ∨ 0 < vP n p by omega) with hu | hv
    · rcases hloc.1.1 hu with h | ⟨ℓ, hℓ, hodd, hd⟩
      · omega
      · exact ⟨ℓ, hℓ, hodd, hd.trans (Nat.gcd_dvd_left _ _),
          (hd.trans (Nat.gcd_dvd_right _ _)).trans (Nat.sub_one_dvd_pow_sub_one p 2)⟩
    · rcases hloc.2.1 hv with h | ⟨ℓ, hℓ, hodd, hd⟩
      · omega
      · refine ⟨ℓ, hℓ, hodd, hd.trans (Nat.gcd_dvd_left _ _),
          (hd.trans (Nat.gcd_dvd_right _ _)).trans ?_⟩
        rw [sq_sub_one p (by omega)]
        exact Dvd.intro_left _ rfl
  refine ⟨ℓ, hℓ, ?_, hd1, hd2⟩
  by_contra hlt
  rw [not_lt] at hlt
  have h3 : ℓ ≠ 3 := by
    rintro rfl
    omega
  have h5 : 5 ≤ ℓ := by
    have := hℓ.two_le
    obtain ⟨j, hj⟩ := hodd
    omega
  apply hQ ℓ _ hd2
  have hfl : ℓ ≤ ⌊y1 x⌋₊ := Nat.le_floor hlt
  have hmem : ℓ ∈ primesIcc5 (y1 x) := by
    unfold primesIcc5; rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h5, hfl⟩, hℓ⟩
  unfold R0; rw [Finset.mem_filter]; exact ⟨hmem, hd1⟩
