/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `WilliamsVariants.p211w_sign_class`, Prove2Me theorem 9dba04d8-5155-5f2a-ac9f-05a176d2c726
  https://prove2.me/theorems/9dba04d8-5155-5f2a-ac9f-05a176d2c726
Submission 791c3c90-81ab-463b-a713-c49e7e408d09 by vincentmele,
  submitted 2026-12-24 19:32 UTC, accepted 2026-12-24 19:32 UTC.
Statement by vincentmele, published 2026-12-24 19:32 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-24 19:32 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_WilliamsVariants_p211w_sign_class`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams_G2b5_P02_SignClass

/-!
# The sign class with 2-adic residue 7

The class `g'` of (6.2) of J. M. Shunia, *Infinitely many Williams numbers* (in the form of our public
glue module: `g' ≡ 35 (mod 48)`, `g' ≡ t (mod m)`, `g' ≡ u (mod d u)`, `g'² ≡ 1 (mod L)`), shifted by
`4k·m·w` where `L = 8w` (`w` odd, `3 ∣ w`) and `k·m·w ≡ 3 (mod 4)`: the shift is `≡ 12 (mod 48)`, `≡ 0`
modulo `m` and modulo `L/2 = 4w`, and `8 ∣` (shift) · 2 while `L ∣` (shift)², so the new class is
`≡ 47 (mod 48)`, keeps `t (mod m)`, agrees with `g'` modulo `L/2` (hence with `u` modulo `d u / 2`),
still squares to `1` modulo `L`, and stays prime to `2mL`. This is the change of the 2-adic residue
from `3` to `7` in (6.2).
-/

namespace WilliamsVariants.P211wSign

private lemma shift (L m t g' : ℕ) (hL24 : 24 ∣ L) (hLnot16 : ¬ 16 ∣ L) (hodd : Odd m)
    (hg48 : g' % 48 = 35) (hgm : g' % m = t % m) (hg2 : g' ^ 2 ≡ 1 [MOD L])
    (hgcop : Nat.Coprime g' (2 * m * L)) :
    ∃ g : ℕ, g % 48 = 47 ∧ g % m = t % m ∧ g ≡ g' [MOD L / 2] ∧ g ^ 2 ≡ 1 [MOD L] ∧
      Nat.Coprime g (2 * m * L) := by
  obtain ⟨w, hw⟩ : ∃ w, L = 8 * w := ⟨L / 8, by omega⟩
  have hw2 : w % 2 = 1 := by omega
  have hw3 : 3 ∣ w := by omega
  have hxodd : Odd (m * w) := Nat.odd_mul.mpr ⟨hodd, Nat.odd_iff.mpr hw2⟩
  have hx2 : (m * w) % 2 = 1 := Nat.odd_iff.mp hxodd
  obtain ⟨k, hk⟩ : ∃ k, (k * (m * w)) % 4 = 3 := by
    rcases (by omega : (m * w) % 4 = 1 ∨ (m * w) % 4 = 3) with h | h
    · exact ⟨3, by omega⟩
    · exact ⟨1, by omega⟩
  have hy3 : 3 ∣ k * (m * w) := Dvd.dvd.mul_left (Dvd.dvd.mul_left hw3 m) k
  have hL2 : L / 2 = 4 * w := by omega
  have hcop2m := Nat.coprime_mul_iff_right.mp hgcop
  have hcop2 := (Nat.coprime_mul_iff_right.mp hcop2m.1).1
  have hcopm := (Nat.coprime_mul_iff_right.mp hcop2m.1).2
  have hcopw : Nat.Coprime g' w :=
    Nat.Coprime.coprime_dvd_right ⟨8, by rw [hw]; ring⟩ hcop2m.2
  refine ⟨g' + 4 * (k * (m * w)), by omega, ?_, ?_, ?_, ?_⟩
  · rw [show g' + 4 * (k * (m * w)) = g' + m * (4 * k * w) by ring, Nat.add_mul_mod_self_left]
    exact hgm
  · show (g' + 4 * (k * (m * w))) % (L / 2) = g' % (L / 2)
    rw [hL2, show g' + 4 * (k * (m * w)) = g' + 4 * w * (k * m) by ring, Nat.add_mul_mod_self_left]
  · have hsq : (g' + 4 * (k * (m * w))) ^ 2 = g' ^ 2 + L * (g' * k * m + 2 * k ^ 2 * m ^ 2 * w) := by
      rw [hw]; ring
    show (g' + 4 * (k * (m * w))) ^ 2 % L = 1 % L
    rw [hsq, Nat.add_mul_mod_self_left]
    exact hg2
  · have c2 : Nat.Coprime (g' + 4 * (k * (m * w))) 2 := by
      rw [show g' + 4 * (k * (m * w)) = g' + 2 * (2 * k * m * w) by ring]
      exact (Nat.coprime_add_mul_left_left g' 2 _).mpr hcop2
    have cm : Nat.Coprime (g' + 4 * (k * (m * w))) m := by
      rw [show g' + 4 * (k * (m * w)) = g' + m * (4 * k * w) by ring]
      exact (Nat.coprime_add_mul_left_left g' m _).mpr hcopm
    have cw : Nat.Coprime (g' + 4 * (k * (m * w))) w := by
      rw [show g' + 4 * (k * (m * w)) = g' + w * (4 * k * m) by ring]
      exact (Nat.coprime_add_mul_left_left g' w _).mpr hcopw
    have c8 : Nat.Coprime (g' + 4 * (k * (m * w))) 8 := by
      have h := Nat.Coprime.pow_right 3 c2
      simpa using h
    refine Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr ⟨c2, cm⟩, ?_⟩
    rw [hw]
    exact Nat.coprime_mul_iff_right.mpr ⟨c8, cw⟩

end WilliamsVariants.P211wSign

open WilliamsVariants.P211wSign in
theorem _root_.P2MRelease.sol_WilliamsVariants_p211w_sign_class
    (U : Finset ℕ) (q : ℕ → ℕ) (m t : ℕ)
    (hne : U.Nonempty)
    (hmod : ∀ u ∈ U, u % 24 = 11)
    (hq : ∀ u ∈ U, q u = 1 ∨ ((q u).Prime ∧ 3 < q u ∧ q u ∣ u + 1 ∧ ¬ (q u) ^ 2 ∣ u + 1))
    (hsign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1))
    (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (hum : ∀ u ∈ U, u % m = t % m) :
    let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
    let L : ℕ := U.lcm d
    ∃ g : ℕ,
      g % 48 = 47 ∧
      g % m = t % m ∧
      (∀ u ∈ U, g ≡ u [MOD d u / 2]) ∧
      g ^ 2 ≡ 1 [MOD L] ∧
      Nat.Coprime g (2 * m * L) ∧
      Nat.Coprime L m := by
  classical
  dsimp only
  let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
  let L : ℕ := U.lcm d
  obtain ⟨_g0, _h1, _h2, _h3, _h4, hL24, hLnot16, _h7⟩ :=
    ShuniaWilliams.G2b2.Sign.exists_sign_class U q hne hmod hq hsign
  obtain ⟨g', hg48, hgm, hgdu, hg2, hgcop, hLcopm⟩ :=
    ShuniaWilliams.G2b2.Sign.exists_class_g'_combining U q m t hne hmod hq hsign hm hodd ht hum
  obtain ⟨g, hg47, hgm', hgL2, hgsq, hgcop'⟩ := shift L m t g' hL24 hLnot16 hodd hg48 hgm hg2 hgcop
  refine ⟨g, hg47, hgm', ?_, hgsq, hgcop', hLcopm⟩
  intro u hu
  have h24 : 24 ∣ d u := ShuniaWilliams.G2b2.Sign.d_24_dvd_of_spec (hmod u hu) (hq u hu)
  have h2 : 2 ∣ d u := dvd_trans (by norm_num) h24
  have hdL : d u ∣ L := Finset.dvd_lcm hu
  have hdL2 : d u / 2 ∣ L / 2 := Nat.div_dvd_div h2 hdL
  exact (Nat.ModEq.of_dvd hdL2 hgL2).trans (Nat.ModEq.of_dvd (Nat.div_dvd_of_dvd h2) (hgdu u hu))
