/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `ABCarmichael.p186ct_ap_count`, Prove2Me theorem 79d7a637-5bb9-5d29-98bd-fd4df5cc715c
  https://prove2.me/theorems/79d7a637-5bb9-5d29-98bd-fd4df5cc715c
Submission e1888be8-4187-44b6-b5f9-648d108e6cba by vincentmele,
  submitted 2026-12-23 07:07 UTC, accepted 2026-12-23 07:09 UTC.
Statement by vincentmele, published 2026-12-23 07:06 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-23 07:09 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_ABCarmichael_p186ct_ap_count`;
  2 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
open Real Filter
open scoped Topology

namespace ABCarmichael

private theorem p186ct_ap_count_nat (q : ℕ) (j : ℤ) (d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hdq : Nat.Coprime d q) :
    ∃ c : ℕ, ∀ n : ℕ, ((n : ℤ) ≡ j [ZMOD q] ∧ d ∣ n) ↔ n ≡ c [MOD q * d] := by
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hdq 0 (j % (q : ℤ)).toNat
  refine ⟨c, fun n => ?_⟩
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq
  have hjq : (((j % (q : ℤ)).toNat : ℕ) : ℤ) = j % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hqpos.ne')
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.symm hdq)]
  have h1 : ((n : ℤ) ≡ j [ZMOD q]) ↔ n ≡ c [MOD q] := by
    rw [← Int.natCast_modEq_iff]
    have : (c : ℤ) ≡ j [ZMOD q] := by
      have := (Int.natCast_modEq_iff.mpr hc2)
      rw [hjq] at this
      exact this.trans (Int.mod_modEq j q)
    constructor
    · intro h; exact h.trans this.symm
    · intro h; exact h.trans this
  have h2 : d ∣ n ↔ n ≡ c [MOD d] := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro h; exact h.trans hc1.symm
    · intro h; exact h.trans hc1
  rw [h1, h2]

private theorem p186ct_ap_count_aux (q : ℕ) (j : ℤ) (d : ℕ) (t z : ℝ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hdq : Nat.Coprime d q) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    |(((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter
        (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q] ∧ d ∣ n)).card : ℝ) - z / ((q : ℝ) * d)| ≤ 2 := by
  obtain ⟨c, hc⟩ := p186ct_ap_count_nat q j d hq hd hdq
  have hM : 0 < q * d := Nat.mul_pos hq hd
  have hfil : (Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter
        (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q] ∧ d ∣ n) =
      (Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter (fun n : ℕ => n ≡ c [MOD q * d]) := by
    ext n; simp only [Finset.mem_filter, hc n]
  rw [hfil]
  have hMpos : (0 : ℝ) < ((q : ℝ) * d) := by positivity
  have hMq : (0 : ℚ) < ((q * d : ℕ) : ℚ) := by exact_mod_cast hM
  set a := ⌊t⌋₊ with ha
  set b := ⌊t + z⌋₊ with hb
  have hat : (a : ℝ) ≤ t := Nat.floor_le ht
  have hat' : t < (a : ℝ) + 1 := Nat.lt_floor_add_one t
  have hbt : (b : ℝ) ≤ t + z := Nat.floor_le (by linarith)
  have hbt' : t + z < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  set u : ℚ := ((b : ℚ) - c) / ((q * d : ℕ) : ℚ) with hu
  set v : ℚ := ((a : ℚ) - c) / ((q * d : ℕ) : ℚ) with hv
  have hu1 : (⌊u⌋ : ℚ) ≤ u := Int.floor_le u
  have hu2 : u < ⌊u⌋ + 1 := Int.lt_floor_add_one u
  have hv1 : (⌊v⌋ : ℚ) ≤ v := Int.floor_le v
  have hv2 : v < ⌊v⌋ + 1 := Int.lt_floor_add_one v
  have huv : u - v = ((b : ℚ) - a) / ((q * d : ℕ) : ℚ) := by rw [hu, hv]; ring
  have huvR : ((u - v : ℚ) : ℝ) = ((b : ℝ) - a) / ((q : ℝ) * d) := by
    rw [huv]; push_cast; ring
  have hlow : ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) > ((b : ℝ) - a) / ((q : ℝ) * d) - 1 := by
    rw [← huvR]
    have : ((⌊u⌋ : ℚ) - ⌊v⌋) > u - v - 1 := by linarith
    have h' : (((⌊u⌋ : ℚ) - ⌊v⌋ : ℚ) : ℝ) > ((u - v - 1 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have hhigh : ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) < ((b : ℝ) - a) / ((q : ℝ) * d) + 1 := by
    rw [← huvR]
    have : ((⌊u⌋ : ℚ) - ⌊v⌋) < u - v + 1 := by linarith
    have h' : (((⌊u⌋ : ℚ) - ⌊v⌋ : ℚ) : ℝ) < ((u - v + 1 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have hba1 : ((b : ℝ) - a) / ((q : ℝ) * d) ≤ (z + 1) / ((q : ℝ) * d) :=
    div_le_div_of_nonneg_right (by linarith) hMpos.le
  have hba2 : (z - 1) / ((q : ℝ) * d) ≤ ((b : ℝ) - a) / ((q : ℝ) * d) :=
    div_le_div_of_nonneg_right (by linarith) hMpos.le
  have hz1 : 1 / ((q : ℝ) * d) ≤ 1 := by
    rw [div_le_one hMpos]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hsplit1 : (z + 1) / ((q : ℝ) * d) = z / ((q : ℝ) * d) + 1 / ((q : ℝ) * d) := by ring
  have hsplit2 : (z - 1) / ((q : ℝ) * d) = z / ((q : ℝ) * d) - 1 / ((q : ℝ) * d) := by ring
  have hz0 : 0 ≤ z / ((q : ℝ) * d) := by positivity
  have hcardZ : (((Finset.Ioc a b).filter (fun n : ℕ => n ≡ c [MOD q * d])).card : ℤ) =
      max (⌊u⌋ - ⌊v⌋) 0 := by
    have := Nat.Ioc_filter_modEq_card a b hM c
    convert this using 2
  have hcardR : ((((Finset.Ioc a b).filter (fun n : ℕ => n ≡ c [MOD q * d])).card : ℕ) : ℝ) =
      ((max (⌊u⌋ - ⌊v⌋) 0 : ℤ) : ℝ) := by
    rw [← hcardZ]; push_cast; rfl
  rw [hcardR]
  rcases le_total (⌊u⌋ - ⌊v⌋) 0 with h | h
  · rw [max_eq_right h]
    have h0 : ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    push_cast
    rw [abs_le]; constructor <;> linarith
  · rw [max_eq_left h]
    rw [abs_le]; constructor <;> linarith

end ABCarmichael

open ABCarmichael

theorem _root_.P2MRelease.sol_ABCarmichael_p186ct_ap_count (q : ℕ) (j : ℤ) (d : ℕ) (t z : ℝ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hdq : Nat.Coprime d q) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    |(((Finset.Ioc ⌊t⌋₊ ⌊t + z⌋₊).filter
        (fun n : ℕ => (n : ℤ) ≡ j [ZMOD q] ∧ d ∣ n)).card : ℝ) - z / ((q : ℝ) * d)| ≤ 2 := by
  exact p186ct_ap_count_aux q j d t z hq hd hdq ht hz
