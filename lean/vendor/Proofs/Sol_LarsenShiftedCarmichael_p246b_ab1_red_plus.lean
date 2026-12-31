/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_red_plus`, Prove2Me theorem a19f8c73-7e9c-5583-b51a-c7305671bc91
  https://prove2.me/theorems/a19f8c73-7e9c-5583-b51a-c7305671bc91
Submission 42d773e0-585f-4ec3-83d6-aab82e873ac0 by vincentmele,
  submitted 2026-12-31 03:03 UTC, accepted 2026-12-31 03:07 UTC.
Statement by vincentmele, published 2026-12-31 02:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 03:07 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_red_plus`;
  30 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_resid
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_extend
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_dir
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_final

namespace P262AB1RP
open LarsenShiftedCarmichael

private lemma three_dvd_lcm {a b : ℕ} (h : 3 ∣ Nat.lcm a b) : 3 ∣ a ∨ 3 ∣ b :=
  (Nat.Prime.dvd_mul Nat.prime_three).1 (h.trans (Nat.lcm_dvd_mul a b))

private lemma four_dvd_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 4 ∣ Nat.lcm a b) : 4 ∣ a ∨ 4 ∣ b := by
  by_contra hn
  have hn := not_or.1 hn
  have h2 : 2 ^ 2 ∣ Nat.lcm a b := by simpa using h
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.lcm_ne_zero ha hb),
    Nat.factorization_lcm ha hb] at h2
  simp only [Finsupp.sup_apply] at h2
  have h3 : ¬ 2 ^ 2 ∣ a := by simpa using hn.1
  have h4 : ¬ 2 ^ 2 ∣ b := by simpa using hn.2
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha] at h3
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb] at h4
  omega

private lemma prime_cases (ℓ : ℕ) (hℓ : ℓ.Prime) : ℓ = 2 ∨ ℓ = 3 ∨ 5 ≤ ℓ := by
  have := hℓ.two_le
  have h4 : ℓ ≠ 4 := by rintro rfl; norm_num at hℓ
  omega

private lemma gcd_dvd_six (m N : ℕ) (hm : m ≠ 0) (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N)
    (hl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → ¬ ℓ ∣ N) : Nat.gcd m N ∣ 6 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro ℓ k hℓ hdvd
  have hm' : ℓ ^ k ∣ m := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hp' : ℓ ^ k ∣ N := hdvd.trans (Nat.gcd_dvd_right _ _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hℓm : ℓ ∣ m := (dvd_pow_self ℓ hk.ne').trans hm'
  have hℓp : ℓ ∣ N := (dvd_pow_self ℓ hk.ne').trans hp'
  rcases prime_cases ℓ hℓ with rfl | rfl | h5
  · have hk1 : k ≤ 1 := by
      by_contra hk2
      exact h4 ((pow_dvd_pow 2 (by omega : 2 ≤ k)).trans hp' |> fun h => by simpa using h)
    interval_cases k <;> decide
  · have hk1 : k ≤ 1 := by
      by_contra hk2
      exact h9 ((pow_dvd_pow 3 (by omega : 2 ≤ k)).trans hp' |> fun h => by simpa using h)
    interval_cases k <;> decide
  · exact absurd hℓp (hl ℓ hℓ h5 hℓm)

private lemma gcd_dvd_four (m N : ℕ) (hm : m ≠ 0) (h8 : ¬ 8 ∣ N) (h3 : ¬ 3 ∣ N)
    (hl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m → ¬ ℓ ∣ N) : Nat.gcd m N ∣ 4 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro ℓ k hℓ hdvd
  have hm' : ℓ ^ k ∣ m := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hp' : ℓ ^ k ∣ N := hdvd.trans (Nat.gcd_dvd_right _ _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hℓm : ℓ ∣ m := (dvd_pow_self ℓ hk.ne').trans hm'
  have hℓp : ℓ ∣ N := (dvd_pow_self ℓ hk.ne').trans hp'
  rcases prime_cases ℓ hℓ with rfl | rfl | h5
  · have hk1 : k ≤ 2 := by
      by_contra hk2
      exact h8 ((pow_dvd_pow 2 (by omega : 3 ≤ k)).trans hp' |> fun h => by simpa using h)
    interval_cases k <;> decide
  · exact absurd hℓp h3
  · exact absurd hℓp (hl ℓ hℓ h5 hℓm)

/-- A divisor `d` of `12` divides `r − b` if `r ≡ b` modulo `2`, `3`, `4` whenever these divide `d`. -/
private lemma hpr_of (d : ℕ) (r b : ℤ) (hd : d ∣ 12) (h2 : 2 ∣ d → r ≡ b [ZMOD 2])
    (h3 : 3 ∣ d → r ≡ b [ZMOD 3]) (h4 : 4 ∣ d → r ≡ b [ZMOD 4]) : (d : ℤ) ∣ r - b := by
  have hd' := Nat.le_of_dvd (by norm_num) hd
  unfold Int.ModEq at h2 h3 h4
  interval_cases d <;> omega

private lemma kp36 (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ℓ ∣ 36) : ℓ ≤ 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> first | omega | (exfalso; revert h hℓ; decide)

private lemma kp24 (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ℓ ∣ 24) : ℓ ≤ 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> first | omega | (exfalso; revert h hℓ; decide)

private lemma coprime_big (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (h : m < p) : Nat.Coprime p m :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by have := Nat.le_of_dvd hm hd; omega)

private lemma not_dvd_pred (p ℓ : ℕ) (hℓ5 : 5 ≤ ℓ) (h : p % ℓ = 2) : ¬ ℓ ∣ p - 1 := by
  intro hd
  have h1 := Nat.div_add_mod p ℓ
  rw [h] at h1
  have h2 : ℓ ∣ ℓ * (p / ℓ) + 1 := by
    have e : p - 1 = ℓ * (p / ℓ) + 1 := by omega
    rw [← e]; exact hd
  have h3 : ℓ ∣ 1 := (Nat.dvd_add_right (dvd_mul_right ℓ _)).1 h2
  have := Nat.le_of_dvd (by norm_num) h3
  omega

/-- No prime of `g b` divides `p − 1`, for `p ≡ 2` modulo the primes `≥ 5` of `m b`. -/
private lemma hpg_plus (g bb m p : ℕ) (hgm : g ∣ m) (hodd : Odd (g * bb)) (hp1 : 1 ≤ p)
    (h3 : 3 ∣ g * bb → ¬ 3 ∣ p - 1)
    (hl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m * bb → p % ℓ = 2) :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g * bb → ¬ (ℓ : ℤ) ∣ (p : ℤ) - 1 := by
  intro ℓ hℓ hd hdz
  have e : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := by omega
  rw [e] at hdz
  have hd' : ℓ ∣ p - 1 := Int.natCast_dvd_natCast.1 hdz
  rcases prime_cases ℓ hℓ with rfl | rfl | h5
  · obtain ⟨j, hj⟩ := hodd; omega
  · exact h3 hd hd'
  · have hlm : ℓ ∣ m * bb := hd.trans (Nat.mul_dvd_mul_right hgm bb)
    exact not_dvd_pred p ℓ h5 (hl ℓ hℓ h5 hlm) hd'

private lemma natAbs_plus (p : ℕ) (hp : 1 ≤ p) : ((p : ℤ) - 1).natAbs = p - 1 := by omega

private lemma lam_pos (M : ℕ) : 0 < lambdaA 1 M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega

private lemma exist3 (g μ m lam : ℕ) (ρ r b : ℤ) (hr : r = (g : ℤ) * ρ)
    (K1 : 3 ∣ lam → ¬ 3 ∣ g ∧ ¬ (3 : ℤ) ∣ b) (K5 : 3 ∣ lam → 3 ∣ m → r ≡ b [ZMOD 3])
    (K7 : 3 ∣ μ → ¬ (3 : ℤ) ∣ ρ) (hm3 : 3 ∣ μ → 3 ∣ m) :
    ∃ x : ℤ, (x = 1 ∨ x = 2) ∧ (3 ∣ lam → (g : ℤ) * x ≡ b [ZMOD 3]) ∧ (3 ∣ μ → ρ ≡ x [ZMOD 3]) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (g : ℤ) % 3 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ρ % 3 = w := ⟨_, rfl⟩
  have hruw : r % 3 = (u * w) % 3 := by rw [hr, Int.mul_emod, hu, hw]
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  have hw' : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  unfold Int.ModEq at *
  by_cases hμ3 : 3 ∣ μ
  · rcases hw' with rfl | rfl | rfl
    · exact absurd (show (3 : ℤ) ∣ ρ by omega) (K7 hμ3)
    · refine ⟨1, Or.inl rfl, fun hl => ?_, fun _ => by omega⟩
      have := K5 hl (hm3 hμ3)
      rcases hu' with rfl | rfl | rfl <;> norm_num at hruw <;> omega
    · refine ⟨2, Or.inr rfl, fun hl => ?_, fun _ => by omega⟩
      have := K5 hl (hm3 hμ3)
      rcases hu' with rfl | rfl | rfl <;> norm_num at hruw <;> omega
  · by_cases hl3 : 3 ∣ lam
    · obtain ⟨hg3, hb3⟩ := K1 hl3
      have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hu' with rfl | rfl | rfl
      · omega
      · rcases hb' with hb' | hb'
        · exact ⟨1, Or.inl rfl, fun _ => by omega, fun h => absurd h hμ3⟩
        · exact ⟨2, Or.inr rfl, fun _ => by omega, fun h => absurd h hμ3⟩
      · rcases hb' with hb' | hb'
        · exact ⟨2, Or.inr rfl, fun _ => by omega, fun h => absurd h hμ3⟩
        · exact ⟨1, Or.inl rfl, fun _ => by omega, fun h => absurd h hμ3⟩
    · exact ⟨1, Or.inl rfl, fun h => absurd h hl3, fun h => absurd h hμ3⟩

private lemma exist4 (g μ m lam : ℕ) (ρ r b : ℤ) (hr : r = (g : ℤ) * ρ) (hgo : (g : ℤ) % 2 = 1)
    (hbo : b % 2 = 1) (K4 : 4 ∣ lam → 4 ∣ m → r ≡ b [ZMOD 4]) (K9 : 2 ∣ μ → ¬ (2 : ℤ) ∣ ρ)
    (hm4 : 4 ∣ μ → 4 ∣ m) :
    ∃ y : ℤ, (y = 1 ∨ y = 3) ∧ (4 ∣ lam → (g : ℤ) * y ≡ b [ZMOD 4]) ∧ (4 ∣ μ → ρ ≡ y [ZMOD 4]) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (g : ℤ) % 4 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ρ % 4 = w := ⟨_, rfl⟩
  have hruw : r % 4 = (u * w) % 4 := by rw [hr, Int.mul_emod, hu, hw]
  have hu' : u = 1 ∨ u = 3 := by omega
  have hw' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  unfold Int.ModEq at *
  by_cases hμ4 : 4 ∣ μ
  · have h2 : ¬ (2 : ℤ) ∣ ρ := K9 (dvd_trans (by norm_num) hμ4)
    rcases hw' with rfl | rfl | rfl | rfl
    · omega
    · refine ⟨1, Or.inl rfl, fun hl => ?_, fun _ => by omega⟩
      have := K4 hl (hm4 hμ4)
      rcases hu' with rfl | rfl <;> norm_num at hruw <;> omega
    · omega
    · refine ⟨3, Or.inr rfl, fun hl => ?_, fun _ => by omega⟩
      have := K4 hl (hm4 hμ4)
      rcases hu' with rfl | rfl <;> norm_num at hruw <;> omega
  · have hb' : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases hu' with rfl | rfl <;> rcases hb' with hb' | hb'
    · exact ⟨1, Or.inl rfl, fun _ => by omega, fun h => absurd h hμ4⟩
    · exact ⟨3, Or.inr rfl, fun _ => by omega, fun h => absurd h hμ4⟩
    · exact ⟨3, Or.inr rfl, fun _ => by omega, fun h => absurd h hμ4⟩
    · exact ⟨1, Or.inl rfl, fun _ => by omega, fun h => absurd h hμ4⟩

/-- Case (α): with `4 ∤ m` or `r ≡ b (mod 4)`, the residue `y` with `g y ≡ b (mod 4)` is the class mod 4. -/
private lemma y4 (g μ m : ℕ) (ρ r b : ℤ) (hr : r = (g : ℤ) * ρ) (hgo : (g : ℤ) % 2 = 1) (hbo : b % 2 = 1)
    (hN4 : ¬ (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b)) (hm4 : 4 ∣ μ → 4 ∣ m) :
    ∃ y : ℤ, (y = 1 ∨ y = 3) ∧ (g : ℤ) * y ≡ b [ZMOD 4] ∧ (4 ∣ μ → ρ ≡ y [ZMOD 4]) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (g : ℤ) % 4 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ρ % 4 = w := ⟨_, rfl⟩
  have hruw : r % 4 = (u * w) % 4 := by rw [hr, Int.mul_emod, hu, hw]
  have hu' : u = 1 ∨ u = 3 := by omega
  have hw' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
  have hb' : b % 4 = 1 ∨ b % 4 = 3 := by omega
  unfold Int.ModEq
  rcases hu' with rfl | rfl <;> rcases hb' with hb' | hb'
  · refine ⟨1, Or.inl rfl, by omega, fun h => ?_⟩
    have := hm4 h
    rcases hw' with rfl | rfl | rfl | rfl <;> norm_num at hruw <;> omega
  · refine ⟨3, Or.inr rfl, by omega, fun h => ?_⟩
    have := hm4 h
    rcases hw' with rfl | rfl | rfl | rfl <;> norm_num at hruw <;> omega
  · refine ⟨3, Or.inr rfl, by omega, fun h => ?_⟩
    have := hm4 h
    rcases hw' with rfl | rfl | rfl | rfl <;> norm_num at hruw <;> omega
  · refine ⟨1, Or.inl rfl, by omega, fun h => ?_⟩
    have := hm4 h
    rcases hw' with rfl | rfl | rfl | rfl <;> norm_num at hruw <;> omega

/-- Case (β): with `3 ∤ b` and `r ≡ b (mod 3)` when `3 ∣ m`, the residue `x` with `g x ≡ b (mod 3)`. -/
private lemma x3 (g μ m : ℕ) (ρ r b : ℤ) (hr : r = (g : ℤ) * ρ)
    (hN3 : ¬ ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b))) (hm3 : 3 ∣ μ → 3 ∣ m)
    (hg3 : 3 ∣ g → 3 ∣ m) :
    ∃ x : ℤ, (x = 1 ∨ x = 2) ∧ (g : ℤ) * x ≡ b [ZMOD 3] ∧ (3 ∣ μ → ρ ≡ x [ZMOD 3]) ∧
      ¬ 3 ∣ g ∧ ¬ (3 : ℤ) ∣ b := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (g : ℤ) % 3 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ρ % 3 = w := ⟨_, rfl⟩
  have hruw : r % 3 = (u * w) % 3 := by rw [hr, Int.mul_emod, hu, hw]
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  have hw' : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  have hb3 : ¬ (3 : ℤ) ∣ b := fun h => hN3 (Or.inl h)
  have hrb : 3 ∣ m → (3 : ℤ) ∣ r - b := fun h => by
    by_contra hn; exact hN3 (Or.inr ⟨h, hn⟩)
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  unfold Int.ModEq
  rcases hu' with rfl | rfl | rfl
  · exfalso
    have h3g : 3 ∣ g := by omega
    have := hrb (hg3 h3g)
    rcases hw' with rfl | rfl | rfl <;> norm_num at hruw <;> omega
  · rcases hb' with hb' | hb'
    · refine ⟨1, Or.inl rfl, by omega, fun h => ?_, by omega, hb3⟩
      have := hrb (hm3 h)
      rcases hw' with rfl | rfl | rfl <;> norm_num at hruw <;> omega
    · refine ⟨2, Or.inr rfl, by omega, fun h => ?_, by omega, hb3⟩
      have := hrb (hm3 h)
      rcases hw' with rfl | rfl | rfl <;> norm_num at hruw <;> omega
  · rcases hb' with hb' | hb'
    · refine ⟨2, Or.inr rfl, by omega, fun h => ?_, by omega, hb3⟩
      have := hrb (hm3 h)
      rcases hw' with rfl | rfl | rfl <;> norm_num at hruw <;> omega
    · refine ⟨1, Or.inl rfl, by omega, fun h => ?_, by omega, hb3⟩
      have := hrb (hm3 h)
      rcases hw' with rfl | rfl | rfl <;> norm_num at hruw <;> omega

private structure Res (b : ℤ) (m : ℕ) (r ρ : ℤ) (μ : ℕ) : Prop where
  hμ : 0 < μ
  hrρ : r = (Int.gcd r m : ℤ) * ρ
  hmμ : m = Int.gcd r m * μ
  C1 : Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
    Nat.Coprime (Int.gcd r m) (lambdaA 1 (Int.gcd r m)) ∧ Int.gcd b (lambdaA 1 (Int.gcd r m)) = 1
  C2 : ((Nat.gcd (lambdaA 1 (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b
  K1 : 3 ∣ lambdaA 1 (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m ∧ ¬ (3 : ℤ) ∣ b
  K5 : 3 ∣ lambdaA 1 (Int.gcd r m) → 3 ∣ m → r ≡ b [ZMOD 3]
  K4 : 4 ∣ lambdaA 1 (Int.gcd r m) → 4 ∣ m → r ≡ b [ZMOD 4]
  K2 : 2 ∣ m → r ≡ b [ZMOD 2]
  K7 : 3 ∣ μ → ¬ (3 : ℤ) ∣ ρ
  K9 : 2 ∣ μ → ¬ (2 : ℤ) ∣ ρ
  K10 : 4 ∣ m → 4 ∣ μ
  C3 : (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ →
    (ρ ≡ 1 [ZMOD 12] ∨ ρ ≡ 11 [ZMOD 12])

/-- `A3 x`: the class of `r mod m` is `≡ x (mod 3)` wherever it is fixed modulo 3. -/
private def A3 (b : ℤ) (m : ℕ) (r ρ : ℤ) (μ : ℕ) (x : ℤ) : Prop :=
  (3 ∣ lambdaA 1 (Int.gcd r m) → ((Int.gcd r m : ℕ) : ℤ) * x ≡ b [ZMOD 3]) ∧ (3 ∣ μ → ρ ≡ x [ZMOD 3])

private def A4 (b : ℤ) (m : ℕ) (r ρ : ℤ) (μ : ℕ) (y : ℤ) : Prop :=
  (4 ∣ lambdaA 1 (Int.gcd r m) → ((Int.gcd r m : ℕ) : ℤ) * y ≡ b [ZMOD 4]) ∧ (4 ∣ μ → ρ ≡ y [ZMOD 4])

private def Good (b : ℤ) (m : ℕ) (r ρ : ℤ) (μ : ℕ) : Prop :=
  (A3 b m r ρ μ 1 ∧ A4 b m r ρ μ 1) ∨ (A3 b m r ρ μ 2 ∧ A4 b m r ρ μ 3)

private def Concl (b : ℤ) (m : ℕ) (r : ℤ) : Prop :=
  ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
    P₀.primeFactors.card ≤ 1 ∧
    r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible 1 b r' (P₀ * m) ∧
    Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass 1 b r' (P₀ * m) t ∧ ABStar 1 t

private lemma Res.hm3 {b : ℤ} {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res b m r ρ μ) : 3 ∣ μ → 3 ∣ m := fun h => by
  rw [R.hmμ]; exact Dvd.dvd.mul_left h _

private lemma Res.hm4 {b : ℤ} {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res b m r ρ μ) : 4 ∣ μ → 4 ∣ m := fun h => by
  rw [R.hmμ]; exact Dvd.dvd.mul_left h _

private lemma Res.hg3 {b : ℤ} {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res b m r ρ μ) :
    3 ∣ Int.gcd r m → 3 ∣ m := fun h => by
  rw [R.hmμ]; exact Dvd.dvd.mul_right h _

private lemma Res.godd {b : ℤ} {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res b m r ρ μ) :
    ((Int.gcd r m : ℕ) : ℤ) % 2 = 1 := by
  obtain ⟨j, hj⟩ := R.C1.1; omega

/-- Case (γ): under N4 and N3 the class satisfies (★): `C3` is exactly what is needed. -/
private lemma gamma {b : ℤ} (hb : Odd b) {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res b m r ρ μ)
    (hN4 : 4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) (hN3 : (3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) :
    Good b m r ρ μ := by
  have h4l : ¬ 4 ∣ lambdaA 1 (Int.gcd r m) := fun h => by
    have := R.K4 h hN4.1
    exact hN4.2 (by have := Int.ModEq.dvd this.symm; exact this)
  have h3l : ¬ 3 ∣ lambdaA 1 (Int.gcd r m) := fun h => by
    obtain ⟨-, hb3⟩ := R.K1 h
    rcases hN3 with h' | ⟨h3m, h'⟩
    · exact hb3 h'
    · exact h' (Int.ModEq.dvd (R.K5 h h3m).symm)
  have h4μ : 4 ∣ μ := R.K10 hN4.1
  have hρo : ¬ (2 : ℤ) ∣ ρ := R.K9 (dvd_trans (by norm_num) h4μ)
  unfold Good A3 A4
  by_cases h3μ : 3 ∣ μ
  · rcases R.C3 hN4 hN3 h3μ with h | h
    · left
      unfold Int.ModEq at h
      exact ⟨⟨fun h' => absurd h' h3l, fun _ => by unfold Int.ModEq; omega⟩,
        ⟨fun h' => absurd h' h4l, fun _ => by unfold Int.ModEq; omega⟩⟩
    · right
      unfold Int.ModEq at h
      exact ⟨⟨fun h' => absurd h' h3l, fun _ => by unfold Int.ModEq; omega⟩,
        ⟨fun h' => absurd h' h4l, fun _ => by unfold Int.ModEq; omega⟩⟩
  · have : ρ % 4 = 1 ∨ ρ % 4 = 3 := by omega
    rcases this with h | h
    · left
      exact ⟨⟨fun h' => absurd h' h3l, fun h' => absurd h' h3μ⟩,
        ⟨fun h' => absurd h' h4l, fun _ => by unfold Int.ModEq; omega⟩⟩
    · right
      exact ⟨⟨fun h' => absurd h' h3l, fun h' => absurd h' h3μ⟩,
        ⟨fun h' => absurd h' h4l, fun _ => by unfold Int.ModEq; omega⟩⟩

private lemma branch_none (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (R : Res b m r ρ μ) (hG : Good b m r ρ μ) : Concl b m r := by
  have hm1 : 1 * m = m := one_mul m
  have key : ∃ e : ℤ, ABStar 1 e ∧ (3 ∣ μ → ρ ≡ 1 * e [ZMOD 3]) ∧ (4 ∣ μ → ρ ≡ 1 * e [ZMOD 4]) ∧
      (3 ∣ lambdaA 1 (1 * Int.gcd r m) → 1 * ((Int.gcd r m : ℕ) : ℤ) * e ≡ b [ZMOD 3]) ∧
      (4 ∣ lambdaA 1 (1 * Int.gcd r m) → 1 * ((Int.gcd r m : ℕ) : ℤ) * e ≡ b [ZMOD 4]) := by
    rw [one_mul]
    rcases hG with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ | ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    · refine ⟨1, Or.inl (Int.ModEq.refl _), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := a2 h; unfold Int.ModEq at *; omega
      · have := b2 h; unfold Int.ModEq at *; omega
      · have := a1 h; unfold Int.ModEq at *; omega
      · have := b1 h; unfold Int.ModEq at *; omega
    · refine ⟨11, Or.inr ⟨rfl, Int.ModEq.refl _⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := a2 h; unfold Int.ModEq at *; omega
      · have := b2 h; unfold Int.ModEq at *; omega
      · have := a1 h; unfold Int.ModEq at *; omega
      · have := b1 h; unfold Int.ModEq at *; omega
  obtain ⟨e, he, k1, k2, k3, k4⟩ := key
  obtain ⟨hc, t, ht, hst⟩ := p246b_ab1_final 1 b (Or.inl rfl) hb m hm r ρ μ R.hμ R.hrρ R.hmμ 1
    one_pos odd_one r (Int.ModEq.refl _) (by rw [hm1]; simp) (by rw [hm1]; exact R.C1)
    (by rw [hm1]; exact R.C2) e he 1 1 (Or.inl rfl) (Or.inl rfl) (Int.ModEq.refl _) (Int.ModEq.refl _)
    k1 k2 k3 k4
  exact ⟨1, r, one_pos, squarefree_one, Nat.coprime_one_left _, by simp, Int.ModEq.refl _,
    Int.modEq_one, hc, by simp, t, ht, hst⟩

/-- Case (α): `¬ N4`; one prime `p ≡ 5 (mod 24)`. -/
private lemma branch_alpha (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (R : Res b m r ρ μ) (hG : ¬ Good b m r ρ μ) (hN4 : ¬ (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b)) (p : ℕ)
    (hp : p.Prime) (hpK : p % 24 = 5) (hpm : m + b.natAbs + 1 < p)
    (hpl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m * b.natAbs → p % ℓ = 2) : Concl b m r := by
  have hbo : b % 2 = 1 := by obtain ⟨j, hj⟩ := hb; omega
  obtain ⟨y, hy, hgy, hρy⟩ := y4 (Int.gcd r m) μ m ρ r b R.hrρ R.godd hbo hN4 R.hm4
  obtain ⟨x, hx, hx1, hx2⟩ := exist3 (Int.gcd r m) μ m (lambdaA 1 (Int.gcd r m)) ρ r b R.hrρ R.K1
    R.K5 R.K7 R.hm3
  have hA4y : A4 b m r ρ μ y := ⟨fun _ => hgy, hρy⟩
  have hA3x : A3 b m r ρ μ x := ⟨hx1, hx2⟩
  -- the residue modulo 3 of the new class
  have key : ∃ e : ℤ, ABStar 1 e ∧ (3 ∣ μ → ρ ≡ 2 * e [ZMOD 3]) ∧ (4 ∣ μ → ρ ≡ 1 * e [ZMOD 4]) ∧
      (3 ∣ lambdaA 1 (Int.gcd r m) → 2 * ((Int.gcd r m : ℕ) : ℤ) * e ≡ b [ZMOD 3]) ∧
      1 * ((Int.gcd r m : ℕ) : ℤ) * e ≡ b [ZMOD 4] := by
    rcases hy with rfl | rfl
    · have hx2' : x = 2 := by
        rcases hx with rfl | rfl
        · exact absurd (Or.inl ⟨hA3x, hA4y⟩) hG
        · rfl
      subst hx2'
      refine ⟨1, Or.inl (Int.ModEq.refl _), fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
      · have := hx2 h; unfold Int.ModEq at *; omega
      · have := hρy h; unfold Int.ModEq at *; omega
      · have := hx1 h; unfold Int.ModEq at *; omega
      · unfold Int.ModEq at *; omega
    · have hx1' : x = 1 := by
        rcases hx with rfl | rfl
        · rfl
        · exact absurd (Or.inr ⟨hA3x, hA4y⟩) hG
      subst hx1'
      refine ⟨11, Or.inr ⟨rfl, Int.ModEq.refl _⟩, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
      · have := hx2 h; unfold Int.ModEq at *; omega
      · have := hρy h; unfold Int.ModEq at *; omega
      · have := hx1 h; unfold Int.ModEq at *; omega
      · unfold Int.ModEq at *; omega
  obtain ⟨e, he, k1, k2, k3, k4⟩ := key
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 (by rintro rfl; simp at hb)
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hodd : Odd (Int.gcd r m * b.natAbs) := R.C1.1.mul (Int.natAbs_odd.2 hb)
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨r₁, hr₁m, hr₁p, hgcd, hlam, hC1, hC2⟩ := p246b_ab1_extend 1 b (Or.inl rfl) hb m hm r
    R.C1 R.C2 p hp hpm (hpg_plus _ _ m p hgm hodd hp1 (fun _ => by omega) hpl)
    (by
      rw [natAbs_plus p hp1]
      have hd4 : Nat.gcd m (p - 1) ∣ 4 := gcd_dvd_four m (p - 1) hm.ne' (by omega) (by omega)
        (fun ℓ hℓ h5 hℓm => not_dvd_pred p ℓ h5 (hpl ℓ hℓ h5 (dvd_mul_of_dvd_left hℓm _)))
      exact hpr_of _ r b (hd4.trans (by norm_num))
        (fun h => R.K2 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => absurd (h.trans hd4) (by norm_num))
        (fun h => by
          have h4m : 4 ∣ m := h.trans (Nat.gcd_dvd_left _ _)
          have : (4 : ℤ) ∣ r - b := by by_contra hn; exact hN4 ⟨h4m, hn⟩
          exact (Int.modEq_iff_dvd.2 this).symm))
  have hcop : Nat.Coprime p (m * b.natAbs) :=
    Nat.Coprime.mul_right (coprime_big p m hp hm (by omega)) (coprime_big p _ hp hbn (by omega))
  obtain ⟨hc, t, ht, hst⟩ := p246b_ab1_final 1 b (Or.inl rfl) hb m hm r ρ μ R.hμ R.hrρ R.hmμ p
    hp.pos (hp.odd_of_ne_two (by omega)) r₁ hr₁m hgcd hC1 hC2 e he 2 1 (Or.inr rfl) (Or.inl rfl)
    (by unfold Int.ModEq; omega) (by unfold Int.ModEq; omega) k1 k2
    (fun h => by
      rw [hlam] at h
      rcases three_dvd_lcm h with h | h
      · exact k3 h
      · rw [natAbs_plus p hp1] at h; omega)
    (fun _ => k4)
  refine ⟨p, r₁, hp.pos, hp.squarefree, hcop, ?_, hr₁m, hr₁p, hc, ?_, t, ht, hst⟩
  · rw [hp.primeFactors]; simp
  · rw [← Nat.cast_mul]; exact hgcd

/-- Case (β): `N4` and `¬ N3`; one prime `p ≡ 7 (mod 36)`. -/
private lemma branch_beta (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (R : Res b m r ρ μ) (hG : ¬ Good b m r ρ μ)
    (hN3 : ¬ ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b))) (p : ℕ)
    (hp : p.Prime) (hpK : p % 36 = 7) (hpm : m + b.natAbs + 1 < p)
    (hpl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m * b.natAbs → p % ℓ = 2) : Concl b m r := by
  have hbo : b % 2 = 1 := by obtain ⟨j, hj⟩ := hb; omega
  obtain ⟨x, hx, hgx, hρx, hg3, hb3⟩ := x3 (Int.gcd r m) μ m ρ r b R.hrρ hN3 R.hm3 R.hg3
  obtain ⟨y, hy, hy1, hy2⟩ := exist4 (Int.gcd r m) μ m (lambdaA 1 (Int.gcd r m)) ρ r b R.hrρ R.godd
    hbo R.K4 R.K9 R.hm4
  have hA3x : A3 b m r ρ μ x := ⟨fun _ => hgx, hρx⟩
  have hA4y : A4 b m r ρ μ y := ⟨hy1, hy2⟩
  have key : ∃ e : ℤ, ABStar 1 e ∧ (3 ∣ μ → ρ ≡ 1 * e [ZMOD 3]) ∧ (4 ∣ μ → ρ ≡ 3 * e [ZMOD 4]) ∧
      1 * ((Int.gcd r m : ℕ) : ℤ) * e ≡ b [ZMOD 3] ∧
      (4 ∣ lambdaA 1 (Int.gcd r m) → 3 * ((Int.gcd r m : ℕ) : ℤ) * e ≡ b [ZMOD 4]) := by
    rcases hx with rfl | rfl
    · have hy3 : y = 3 := by
        rcases hy with rfl | rfl
        · exact absurd (Or.inl ⟨hA3x, hA4y⟩) hG
        · rfl
      subst hy3
      refine ⟨1, Or.inl (Int.ModEq.refl _), fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩
      · have := hρx h; unfold Int.ModEq at *; omega
      · have := hy2 h; unfold Int.ModEq at *; omega
      · unfold Int.ModEq at *; omega
      · have := hy1 h; unfold Int.ModEq at *; omega
    · have hy1' : y = 1 := by
        rcases hy with rfl | rfl
        · rfl
        · exact absurd (Or.inr ⟨hA3x, hA4y⟩) hG
      subst hy1'
      refine ⟨11, Or.inr ⟨rfl, Int.ModEq.refl _⟩, fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩
      · have := hρx h; unfold Int.ModEq at *; omega
      · have := hy2 h; unfold Int.ModEq at *; omega
      · unfold Int.ModEq at *; omega
      · have := hy1 h; unfold Int.ModEq at *; omega
  obtain ⟨e, he, k1, k2, k3, k4⟩ := key
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 (by rintro rfl; simp at hb)
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hodd : Odd (Int.gcd r m * b.natAbs) := R.C1.1.mul (Int.natAbs_odd.2 hb)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hrb3 : 3 ∣ m → r ≡ b [ZMOD 3] := fun h => by
    have : (3 : ℤ) ∣ r - b := by by_contra hn; exact hN3 (Or.inr ⟨h, hn⟩)
    exact (Int.modEq_iff_dvd.2 this).symm
  obtain ⟨r₁, hr₁m, hr₁p, hgcd, hlam, hC1, hC2⟩ := p246b_ab1_extend 1 b (Or.inl rfl) hb m hm r
    R.C1 R.C2 p hp hpm
    (hpg_plus _ _ m p hgm hodd hp1 (fun h3 _ => by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
      · exact hg3 h
      · exact hb3 (Int.natCast_dvd.2 h)) hpl)
    (by
      rw [natAbs_plus p hp1]
      have hd6 : Nat.gcd m (p - 1) ∣ 6 := gcd_dvd_six m (p - 1) hm.ne' (by omega) (by omega)
        (fun ℓ hℓ h5 hℓm => not_dvd_pred p ℓ h5 (hpl ℓ hℓ h5 (dvd_mul_of_dvd_left hℓm _)))
      exact hpr_of _ r b (hd6.trans (by norm_num))
        (fun h => R.K2 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => hrb3 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => absurd (h.trans hd6) (by norm_num)))
  have hcop : Nat.Coprime p (m * b.natAbs) :=
    Nat.Coprime.mul_right (coprime_big p m hp hm (by omega)) (coprime_big p _ hp hbn (by omega))
  obtain ⟨hc, t, ht, hst⟩ := p246b_ab1_final 1 b (Or.inl rfl) hb m hm r ρ μ R.hμ R.hrρ R.hmμ p
    hp.pos (hp.odd_of_ne_two (by omega)) r₁ hr₁m hgcd hC1 hC2 e he 1 3 (Or.inl rfl) (Or.inr rfl)
    (by unfold Int.ModEq; omega) (by unfold Int.ModEq; omega) k1 k2 (fun _ => k3)
    (fun h => by
      rw [hlam] at h
      rcases four_dvd_lcm (lam_pos _).ne' (by rw [natAbs_plus p hp1]; omega) h with h | h
      · exact k4 h
      · rw [natAbs_plus p hp1] at h; omega)
  refine ⟨p, r₁, hp.pos, hp.squarefree, hcop, ?_, hr₁m, hr₁p, hc, ?_, t, ht, hst⟩
  · rw [hp.primeFactors]; simp
  · rw [← Nat.cast_mul]; exact hgcd

end P262AB1RP

open LarsenShiftedCarmichael P262AB1RP in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_red_plus (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsABCompatible 1 b r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
      P₀.primeFactors.card ≤ 1 ∧
      r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible 1 b r' (P₀ * m) ∧
      Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass 1 b r' (P₀ * m) t ∧ ABStar 1 t := by
  obtain ⟨ρ, μ, hμpos, hrρ, hmμ, -, C1, C2, K1, -, K5, K4, K2, K7, K9, K10, -, -, -, C3⟩ :=
    p246b_ab1_resid 1 b (Or.inl rfl) hb m hm r hr
  have R : Res b m r ρ μ := ⟨hμpos, hrρ, hmμ, C1, C2, K1, K5, K4, K2, K7, K9, K10, C3 rfl⟩
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 (by rintro rfl; simp at hb)
  by_cases hG : Good b m r ρ μ
  · exact branch_none b hb m hm r ρ μ R hG
  · by_cases hN4 : 4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b
    · by_cases hN3 : (3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)
      · exact absurd (gamma hb R hN4 hN3) hG
      · obtain ⟨p, hp, hpN, hpK, hpl⟩ := p246b_ab1_dir 36 7 (m * b.natAbs) 2 (by norm_num) kp36
          (by norm_num) (Nat.mul_pos hm hbn).ne' (Or.inr rfl) (m + b.natAbs + 1)
        exact branch_beta b hb m hm r ρ μ R hG hN3 p hp (by omega) hpN hpl
    · obtain ⟨p, hp, hpN, hpK, hpl⟩ := p246b_ab1_dir 24 5 (m * b.natAbs) 2 (by norm_num) kp24
        (by norm_num) (Nat.mul_pos hm hbn).ne' (Or.inr rfl) (m + b.natAbs + 1)
      exact branch_alpha b hb m hm r ρ μ R hG hN4 p hp (by omega) hpN hpl
