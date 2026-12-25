-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams_G2b5_P03_Assembly
import Theorems.Thm_WilliamsVariants_p211w_sign_class

/-!
# The root prime in the class 47 (mod 48)

Corollary 2.2 of J. M. Shunia, *Infinitely many Williams numbers*, applied in the class of
`p211w_sign_class` modulo `2mL`: a prime `p0 > Z` with `p0 ≡ 47 (mod 48)`, `p0 ≡ t (mod m)`,
`p0 ≡ u (mod d u / 2)` on `U`, and `L ∣ p0² - 1` from `g² ≡ 1 (mod L)`; then `d u ∣ L ∣ p0² - 1`.
(The divisibility `d u ∣ p0² - 1` is read off from `L`, not from the congruence at `u`, which now
holds only modulo `d u / 2`.)
-/

open ShuniaWilliams.G2b2 in
theorem solution
    (U : Finset ℕ) (q : ℕ → ℕ) (m t : ℕ)
    (hne : U.Nonempty)
    (hmod : ∀ u ∈ U, u % 24 = 11)
    (hq : ∀ u ∈ U, q u = 1 ∨ ((q u).Prime ∧ 3 < q u ∧ q u ∣ u + 1 ∧ ¬ (q u) ^ 2 ∣ u + 1))
    (hsign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1))
    (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (hum : ∀ u ∈ U, u % m = t % m)
    (C_pp Z0p : ℝ) (hCpp : 0 < C_pp)
    (hprog : ∀ Z : ℝ, Z0p ≤ Z → ∀ L : ℕ, 2 ≤ L → ∀ g : ℕ,
      Nat.Coprime g L →
        ∃ p0 : ℕ, p0.Prime ∧ Z < p0 ∧ p0 ≡ g [MOD L] ∧
          Real.log p0 ≤ C_pp * Real.log (L * Z))
    (Z : ℝ) (hZ : Z0p ≤ Z) (hZ2 : 2 ≤ Z) :
    let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
    let L : ℕ := U.lcm d
    ∃ p0 : ℕ, p0.Prime ∧ Z < p0 ∧
      p0 % 48 = 47 ∧ p0 % m = t % m ∧
      (∀ u ∈ U, p0 ≡ u [MOD d u / 2]) ∧
      L ∣ p0 ^ 2 - 1 ∧
      (∀ u ∈ U, d u ∣ p0 ^ 2 - 1) ∧
      Real.log p0 ≤ C_pp * Real.log ((2 * m * L) * Z) := by
  classical
  dsimp only
  let d : ℕ → ℕ := fun u => (u ^ 2 - 1) / q u
  let L : ℕ := U.lcm d
  obtain ⟨g', hg48, hgm, hgdu, hg2, hgcop, hLcopm⟩ :=
    WilliamsVariants.p211w_sign_class U q m t hne hmod hq hsign hm hodd ht hum
  obtain ⟨u0, hu0⟩ := hne
  have hdu_pos : ∀ u ∈ U, 0 < d u := fun u hu =>
    Sign.d_pos_of_spec (hmod u hu) (hq u hu)
  have hdu_ne : ∀ u ∈ U, d u ≠ 0 := fun u hu => (hdu_pos u hu).ne'
  have h24du : ∀ u ∈ U, 24 ∣ d u := fun u hu =>
    Sign.d_24_dvd_of_spec (hmod u hu) (hq u hu)
  have hLne : L ≠ 0 := by
    intro hL0
    obtain ⟨u, hu, hdu0⟩ := Finset.lcm_eq_zero_iff.mp hL0
    exact hdu_ne u hu hdu0
  have hLpos : 0 < L := Nat.pos_of_ne_zero hLne
  have h24L : 24 ∣ L := dvd_trans (h24du u0 hu0) (Finset.dvd_lcm hu0)
  have hLge24 : 24 ≤ L := Nat.le_of_dvd hLpos h24L
  have hLgt1 : 1 < L := by omega
  have hL0dvd : L ∣ 2 * m * L := ⟨2 * m, by ring⟩
  have hm48 : Nat.Coprime m 48 := Sign.coprime_48_of_odd_sq_add_one' hodd ht
  have hL0_cop : Nat.Coprime g' (2 * m * L) := hgcop
  have hL0_ge2 : 2 ≤ 2 * m * L := by
    have hm2 : 2 ≤ m := by omega
    nlinarith
  obtain ⟨p0, hp0prime, hp0gtZ, hp0mod, hp0log⟩ :=
    hprog Z hZ (2 * m * L) hL0_ge2 g' hL0_cop
  have h48dvd : 48 ∣ 2 * m * L := by
    obtain ⟨k, hk⟩ := h24L
    exact ⟨m * k, by rw [hk]; ring⟩
  have hmL0 : m ∣ 2 * m * L := by
    exact ⟨2 * L, by ring⟩
  have h48mod : p0 ≡ g' [MOD 48] := Nat.ModEq.of_dvd h48dvd hp0mod
  have hmmod : p0 ≡ g' [MOD m] := Nat.ModEq.of_dvd hmL0 hp0mod
  have hp048 : p0 % 48 = 47 := by
    have htmp : p0 % 48 = g' % 48 := h48mod
    rw [htmp, hg48]
  have hp0modm : p0 % m = t % m := by
    have htmp : p0 % m = g' % m := hmmod
    rw [htmp, hgm]
  have hpd : ∀ u ∈ U, p0 ≡ u [MOD d u / 2] := by
    intro u hu
    have hduL : d u ∣ L := Finset.dvd_lcm hu
    have h2du : 2 ∣ d u := dvd_trans (by norm_num : 2 ∣ 24) (h24du u hu)
    have hdu2 : d u / 2 ∣ 2 * m * L := (Nat.div_dvd_of_dvd h2du).trans (dvd_trans hduL hL0dvd)
    exact (Nat.ModEq.of_dvd hdu2 hp0mod).trans (hgdu u hu)
  have hp0_g_L : p0 ≡ g' [MOD L] := Nat.ModEq.of_dvd hL0dvd hp0mod
  have hp0sq1 : L ∣ p0 ^ 2 - 1 := by
    have hp0sq : p0 ^ 2 ≡ 1 [MOD L] :=
      (Nat.ModEq.pow 2 hp0_g_L).trans hg2
    exact dvd_pred_of_modEq_one hLgt1 hp0sq
  have hdusq1 : ∀ u ∈ U, d u ∣ p0 ^ 2 - 1 := fun u hu =>
    dvd_trans (Finset.dvd_lcm hu) hp0sq1
  refine ⟨p0, hp0prime, hp0gtZ, hp048, hp0modm, hpd, hp0sq1, hdusq1, ?_⟩
  simpa only [L, Nat.cast_mul, Nat.cast_ofNat] using hp0log
