/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_red_minus`, Prove2Me theorem 4f595d32-0ab1-5bf8-9921-6600b779c03a
  https://prove2.me/theorems/4f595d32-0ab1-5bf8-9921-6600b779c03a
Submission 44a9ce41-faec-41bf-a6ff-977d5205137d by vincentmele,
  submitted 2026-12-31 02:59 UTC, accepted 2026-12-31 03:03 UTC.
Statement by vincentmele, published 2026-12-31 02:37 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 03:03 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_red_minus`;
  26 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_resid
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_extend
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_dir
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_final

namespace P262AB1RM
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

private lemma not_dvd_succ (p ℓ : ℕ) (hℓ5 : 5 ≤ ℓ) (h : p % ℓ = 1) : ¬ ℓ ∣ p + 1 := by
  intro hd
  have h1 := Nat.div_add_mod p ℓ
  rw [h] at h1
  have h2 : ℓ ∣ ℓ * (p / ℓ) + 2 := by
    have e : p + 1 = ℓ * (p / ℓ) + 2 := by omega
    rw [← e]; exact hd
  have h3 : ℓ ∣ 2 := (Nat.dvd_add_right (dvd_mul_right ℓ _)).1 h2
  have := Nat.le_of_dvd (by norm_num) h3
  omega

/-- No prime of `g b` divides `p + 1`, for `p ≡ 1` modulo the primes `≥ 5` of `m b`. -/
private lemma hpg_minus (g bb m p : ℕ) (hgm : g ∣ m) (hodd : Odd (g * bb)) (h3 : 3 ∣ g * bb → ¬ 3 ∣ p + 1)
    (hl : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m * bb → p % ℓ = 1) :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g * bb → ¬ (ℓ : ℤ) ∣ (p : ℤ) - -1 := by
  intro ℓ hℓ hd hdz
  have e : (p : ℤ) - -1 = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e] at hdz
  have hd' : ℓ ∣ p + 1 := Int.natCast_dvd_natCast.1 hdz
  rcases prime_cases ℓ hℓ with rfl | rfl | h5
  · obtain ⟨j, hj⟩ := hodd; omega
  · exact h3 hd hd'
  · have hlm : ℓ ∣ m * bb := hd.trans (Nat.mul_dvd_mul_right hgm bb)
    exact not_dvd_succ p ℓ h5 (hl ℓ hℓ h5 hlm) hd'

private lemma natAbs_minus (p : ℕ) : ((p : ℤ) - -1).natAbs = p + 1 := by omega

/-- A divisor `d` of `12` divides `r − b` if `r ≡ b` modulo `2`, `3`, `4` whenever these divide `d`. -/
private lemma hpr_of (d : ℕ) (r b : ℤ) (hd : d ∣ 12) (h2 : 2 ∣ d → r ≡ b [ZMOD 2])
    (h3 : 3 ∣ d → r ≡ b [ZMOD 3]) (h4 : 4 ∣ d → r ≡ b [ZMOD 4]) : (d : ℤ) ∣ r - b := by
  have hd' := Nat.le_of_dvd (by norm_num) hd
  unfold Int.ModEq at h2 h3 h4
  interval_cases d <;> omega

private lemma fin3 (g μ m lam : ℕ) (ρ r b : ℤ) (hr : r = (g : ℤ) * ρ)
    (K1 : 3 ∣ lam → ¬ 3 ∣ g ∧ ¬ (3 : ℤ) ∣ b) (K0 : ¬ (3 ∣ g ∧ (3 : ℤ) ∣ b))
    (K5 : 3 ∣ lam → 3 ∣ m → r ≡ b [ZMOD 3]) (K7 : 3 ∣ μ → ¬ (3 : ℤ) ∣ ρ)
    (K11 : 3 ∣ m → 3 ∣ g ∨ 3 ∣ μ) (hm3 : 3 ∣ μ → 3 ∣ m) (hg3 : 3 ∣ g → 3 ∣ m)
    (C3 : ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ → ρ ≡ 1 [ZMOD 3])
    (hn : ¬ ((3 ∣ lam → (g : ℤ) ≡ b [ZMOD 3]) ∧ (3 ∣ μ → ρ ≡ 1 [ZMOD 3]))) :
    ¬ 3 ∣ g ∧ ¬ (3 : ℤ) ∣ b ∧ 2 * (g : ℤ) ≡ b [ZMOD 3] ∧ (3 ∣ μ → ρ ≡ 2 [ZMOD 3]) ∧
      (3 ∣ m → r ≡ b [ZMOD 3]) := by
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (g : ℤ) % 3 = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, ρ % 3 = y := ⟨_, rfl⟩
  have hrxy : r % 3 = (x * y) % 3 := by rw [hr, Int.mul_emod, hx, hy]
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  unfold Int.ModEq at *
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> norm_num at hrxy <;> omega

private lemma fin4 (g μ m lam : ℕ) (ρ r b : ℤ) (hr : r = (g : ℤ) * ρ) (hgo : (g : ℤ) % 2 = 1)
    (hbo : b % 2 = 1) (K4 : 4 ∣ lam → 4 ∣ m → r ≡ b [ZMOD 4]) (K10 : 4 ∣ m → 4 ∣ μ)
    (hμm : 4 ∣ μ → 4 ∣ m) (K9 : 2 ∣ μ → ¬ (2 : ℤ) ∣ ρ)
    (C3 : (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ρ ≡ 1 [ZMOD 4])
    (hn : ¬ ((4 ∣ lam → (g : ℤ) ≡ b [ZMOD 4]) ∧ (4 ∣ μ → ρ ≡ 1 [ZMOD 4]))) :
    3 * (g : ℤ) ≡ b [ZMOD 4] ∧ (4 ∣ μ → ρ ≡ 3 [ZMOD 4]) ∧ (4 ∣ m → r ≡ b [ZMOD 4]) := by
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (g : ℤ) % 4 = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, ρ % 4 = y := ⟨_, rfl⟩
  have hrxy : r % 4 = (x * y) % 4 := by rw [hr, Int.mul_emod, hx, hy]
  have hx' : x = 1 ∨ x = 3 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  unfold Int.ModEq at *
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl <;> norm_num at hrxy <;> omega

private lemma kp36 (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ℓ ∣ 36) : ℓ ≤ 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> first | omega | (exfalso; revert h hℓ; decide)

private lemma kp24 (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ℓ ∣ 24) : ℓ ≤ 3 := by
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases ℓ <;> first | omega | (exfalso; revert h hℓ; decide)

private lemma coprime_big (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (h : m < p) : Nat.Coprime p m :=
  (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => by have := Nat.le_of_dvd hm hd; omega)

private lemma lam_pos (M : ℕ) : 0 < lambdaA (-1) M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    omega

private structure Res (b : ℤ) (m : ℕ) (r ρ : ℤ) (μ : ℕ) : Prop where
  hμ : 0 < μ
  hrρ : r = (Int.gcd r m : ℤ) * ρ
  hmμ : m = Int.gcd r m * μ
  C1 : Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
    Nat.Coprime (Int.gcd r m) (lambdaA (-1) (Int.gcd r m)) ∧ Int.gcd b (lambdaA (-1) (Int.gcd r m)) = 1
  C2 : ((Nat.gcd (lambdaA (-1) (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b
  K1 : 3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m ∧ ¬ (3 : ℤ) ∣ b
  K0 : ¬ (3 ∣ Int.gcd r m ∧ (3 : ℤ) ∣ b)
  K5 : 3 ∣ lambdaA (-1) (Int.gcd r m) → 3 ∣ m → r ≡ b [ZMOD 3]
  K4 : 4 ∣ lambdaA (-1) (Int.gcd r m) → 4 ∣ m → r ≡ b [ZMOD 4]
  K2 : 2 ∣ m → r ≡ b [ZMOD 2]
  K7 : 3 ∣ μ → ¬ (3 : ℤ) ∣ ρ
  K9 : 2 ∣ μ → ¬ (2 : ℤ) ∣ ρ
  K10 : 4 ∣ m → 4 ∣ μ
  K11 : 3 ∣ m → 3 ∣ Int.gcd r m ∨ 3 ∣ μ
  C3a : (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ρ ≡ 1 [ZMOD 4]
  C3b : ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ → ρ ≡ 1 [ZMOD 3]

private def Good3 (b : ℤ) (m : ℕ) (r ρ : ℤ) (μ : ℕ) : Prop :=
  (3 ∣ lambdaA (-1) (Int.gcd r m) → ((Int.gcd r m : ℕ) : ℤ) ≡ b [ZMOD 3]) ∧ (3 ∣ μ → ρ ≡ 1 [ZMOD 3])

private def Good4 (b : ℤ) (m : ℕ) (r ρ : ℤ) (μ : ℕ) : Prop :=
  (4 ∣ lambdaA (-1) (Int.gcd r m) → ((Int.gcd r m : ℕ) : ℤ) ≡ b [ZMOD 4]) ∧ (4 ∣ μ → ρ ≡ 1 [ZMOD 4])

private def Concl (b : ℤ) (m : ℕ) (r : ℤ) : Prop :=
  ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
    P₀.primeFactors.card ≤ 2 ∧
    r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible (-1) b r' (P₀ * m) ∧
    Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass (-1) b r' (P₀ * m) t ∧ ABStar (-1) t

private lemma Res.hm3 {b : ℤ} {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res b m r ρ μ) : 3 ∣ μ → 3 ∣ m := fun h => by
  rw [R.hmμ]; exact Dvd.dvd.mul_left h _

private lemma Res.hm4 {b : ℤ} {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res b m r ρ μ) : 4 ∣ μ → 4 ∣ m := fun h => by
  rw [R.hmμ]; exact Dvd.dvd.mul_left h _

private lemma Res.hg3 {b : ℤ} {m : ℕ} {r ρ : ℤ} {μ : ℕ} (R : Res b m r ρ μ) :
    3 ∣ Int.gcd r m → 3 ∣ m := fun h => by
  rw [R.hmμ]; exact Dvd.dvd.mul_right h _

private lemma branch_none (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (R : Res b m r ρ μ) (h3 : Good3 b m r ρ μ) (h4 : Good4 b m r ρ μ) : Concl b m r := by
  have hm1 : 1 * m = m := one_mul m
  obtain ⟨hc, t, ht, hst⟩ := p246b_ab1_final (-1) b (Or.inr rfl) hb m hm r ρ μ R.hμ R.hrρ R.hmμ 1
    one_pos odd_one r (Int.ModEq.refl _) (by rw [hm1]; simp) (by rw [hm1]; exact R.C1)
    (by rw [hm1]; exact R.C2) 1 (Or.inl (Int.ModEq.refl _)) 1 1 (Or.inl rfl) (Or.inl rfl)
    (Int.ModEq.refl _) (Int.ModEq.refl _)
    (fun h => by rw [mul_one]; exact h3.2 h) (fun h => by rw [mul_one]; exact h4.2 h)
    (fun h => by rw [one_mul] at h; rw [one_mul, mul_one]; exact h3.1 h)
    (fun h => by rw [one_mul] at h; rw [one_mul, mul_one]; exact h4.1 h)
  exact ⟨1, r, one_pos, squarefree_one, Nat.coprime_one_left _, by simp, Int.ModEq.refl _,
    Int.modEq_one, hc, by simp, t, ht, hst⟩

private lemma branch3 (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (R : Res b m r ρ μ) (n3 : ¬ Good3 b m r ρ μ) (h4 : Good4 b m r ρ μ) (p₃ : ℕ) (hp3 : p₃.Prime)
    (hp3K : p₃ % 36 = 5) (hp3m : m + b.natAbs + 1 < p₃)
    (hp3l : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m * b.natAbs → p₃ % ℓ = 1) : Concl b m r := by
  have f3 := fin3 (Int.gcd r m) μ m (lambdaA (-1) (Int.gcd r m)) ρ r b R.hrρ R.K1 R.K0 R.K5 R.K7
    R.K11 R.hm3 R.hg3 R.C3b n3
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 (by rintro rfl; simp at hb)
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hodd : Odd (Int.gcd r m * b.natAbs) := R.C1.1.mul (Int.natAbs_odd.2 hb)
  obtain ⟨r₁, hr₁m, hr₁p, hgcd, hlam, hC1, hC2⟩ := p246b_ab1_extend (-1) b (Or.inr rfl) hb m hm r
    R.C1 R.C2 p₃ hp3 hp3m
    (hpg_minus _ _ m p₃ hgm hodd (fun h3 _ => by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
      · exact f3.1 h
      · exact f3.2.1 (Int.natCast_dvd.2 h)) hp3l)
    (by
      rw [natAbs_minus]
      have hd6 : Nat.gcd m (p₃ + 1) ∣ 6 := gcd_dvd_six m (p₃ + 1) hm.ne' (by omega) (by omega)
        (fun ℓ hℓ h5 hℓm => not_dvd_succ p₃ ℓ h5 (hp3l ℓ hℓ h5 (dvd_mul_of_dvd_left hℓm _)))
      exact hpr_of _ r b (hd6.trans (by norm_num))
        (fun h => R.K2 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => f3.2.2.2.2 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => absurd (h.trans hd6) (by norm_num)))
  have hcop : Nat.Coprime p₃ (m * b.natAbs) :=
    Nat.Coprime.mul_right (coprime_big p₃ m hp3 hm (by omega)) (coprime_big p₃ _ hp3 hbn (by omega))
  obtain ⟨hc, t, ht, hst⟩ := p246b_ab1_final (-1) b (Or.inr rfl) hb m hm r ρ μ R.hμ R.hrρ R.hmμ p₃
    hp3.pos (hp3.odd_of_ne_two (by omega)) r₁ hr₁m hgcd hC1 hC2 1 (Or.inl (Int.ModEq.refl _)) 2 1
    (Or.inr rfl) (Or.inl rfl) (by unfold Int.ModEq; omega) (by unfold Int.ModEq; omega)
    (fun h => by rw [mul_one]; exact f3.2.2.2.1 h) (fun h => by rw [mul_one]; exact h4.2 h)
    (fun _ => by rw [mul_one]; exact f3.2.2.1)
    (fun h => by
      rw [hlam] at h
      rcases four_dvd_lcm (lam_pos _).ne' (by rw [natAbs_minus]; omega) h with h | h
      · rw [one_mul, mul_one]; exact h4.1 h
      · rw [natAbs_minus] at h; omega)
  refine ⟨p₃, r₁, hp3.pos, hp3.squarefree, hcop, ?_, hr₁m, hr₁p, hc, ?_, t, ht, hst⟩
  · rw [hp3.primeFactors]; simp
  · rw [← Nat.cast_mul]; exact hgcd

private lemma branch4 (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (R : Res b m r ρ μ) (h3 : Good3 b m r ρ μ) (n4 : ¬ Good4 b m r ρ μ) (p₄ : ℕ) (hp4 : p₄.Prime)
    (hp4K : p₄ % 24 = 19) (hp4m : m + b.natAbs + 1 < p₄)
    (hp4l : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m * b.natAbs → p₄ % ℓ = 1) : Concl b m r := by
  have f4 := fin4 (Int.gcd r m) μ m (lambdaA (-1) (Int.gcd r m)) ρ r b R.hrρ
    (by obtain ⟨j, hj⟩ := R.C1.1; omega) (by obtain ⟨j, hj⟩ := hb; omega) R.K4 R.K10 R.hm4 R.K9
    R.C3a n4
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 (by rintro rfl; simp at hb)
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hodd : Odd (Int.gcd r m * b.natAbs) := R.C1.1.mul (Int.natAbs_odd.2 hb)
  obtain ⟨r₁, hr₁m, hr₁p, hgcd, hlam, hC1, hC2⟩ := p246b_ab1_extend (-1) b (Or.inr rfl) hb m hm r
    R.C1 R.C2 p₄ hp4 hp4m (hpg_minus _ _ m p₄ hgm hodd (fun _ => by omega) hp4l)
    (by
      rw [natAbs_minus]
      have hd4 : Nat.gcd m (p₄ + 1) ∣ 4 := gcd_dvd_four m (p₄ + 1) hm.ne' (by omega) (by omega)
        (fun ℓ hℓ h5 hℓm => not_dvd_succ p₄ ℓ h5 (hp4l ℓ hℓ h5 (dvd_mul_of_dvd_left hℓm _)))
      exact hpr_of _ r b (hd4.trans (by norm_num))
        (fun h => R.K2 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => absurd (h.trans hd4) (by norm_num))
        (fun h => f4.2.2 (h.trans (Nat.gcd_dvd_left _ _))))
  have hcop : Nat.Coprime p₄ (m * b.natAbs) :=
    Nat.Coprime.mul_right (coprime_big p₄ m hp4 hm (by omega)) (coprime_big p₄ _ hp4 hbn (by omega))
  obtain ⟨hc, t, ht, hst⟩ := p246b_ab1_final (-1) b (Or.inr rfl) hb m hm r ρ μ R.hμ R.hrρ R.hmμ p₄
    hp4.pos (hp4.odd_of_ne_two (by omega)) r₁ hr₁m hgcd hC1 hC2 1 (Or.inl (Int.ModEq.refl _)) 1 3
    (Or.inl rfl) (Or.inr rfl) (by unfold Int.ModEq; omega) (by unfold Int.ModEq; omega)
    (fun h => by rw [mul_one]; exact h3.2 h) (fun h => by rw [mul_one]; exact f4.2.1 h)
    (fun h => by
      rw [hlam] at h
      rcases three_dvd_lcm h with h | h
      · rw [one_mul, mul_one]; exact h3.1 h
      · rw [natAbs_minus] at h; omega)
    (fun _ => by rw [mul_one]; exact f4.1)
  refine ⟨p₄, r₁, hp4.pos, hp4.squarefree, hcop, ?_, hr₁m, hr₁p, hc, ?_, t, ht, hst⟩
  · rw [hp4.primeFactors]; simp
  · rw [← Nat.cast_mul]; exact hgcd

private lemma branch34 (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (R : Res b m r ρ μ) (n3 : ¬ Good3 b m r ρ μ) (n4 : ¬ Good4 b m r ρ μ) (p₃ : ℕ) (hp3 : p₃.Prime)
    (hp3K : p₃ % 36 = 5) (hp3m : m + b.natAbs + 1 < p₃)
    (hp3l : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m * b.natAbs → p₃ % ℓ = 1) (p₄ : ℕ) (hp4 : p₄.Prime)
    (hp4K : p₄ % 24 = 19) (hp4m : p₃ * m + b.natAbs + 1 < p₄)
    (hp4l : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ p₃ * m * b.natAbs → p₄ % ℓ = 1) : Concl b m r := by
  have f3 := fin3 (Int.gcd r m) μ m (lambdaA (-1) (Int.gcd r m)) ρ r b R.hrρ R.K1 R.K0 R.K5 R.K7
    R.K11 R.hm3 R.hg3 R.C3b n3
  have f4 := fin4 (Int.gcd r m) μ m (lambdaA (-1) (Int.gcd r m)) ρ r b R.hrρ
    (by obtain ⟨j, hj⟩ := R.C1.1; omega) (by obtain ⟨j, hj⟩ := hb; omega) R.K4 R.K10 R.hm4 R.K9
    R.C3a n4
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 (by rintro rfl; simp at hb)
  have hbodd : Odd b.natAbs := Int.natAbs_odd.2 hb
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hodd : Odd (Int.gcd r m * b.natAbs) := R.C1.1.mul hbodd
  obtain ⟨r₃, hr₃m, hr₃p, hg₃, hlam₃, hC1₃, hC2₃⟩ := p246b_ab1_extend (-1) b (Or.inr rfl) hb m hm r
    R.C1 R.C2 p₃ hp3 hp3m
    (hpg_minus _ _ m p₃ hgm hodd (fun h3 _ => by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
      · exact f3.1 h
      · exact f3.2.1 (Int.natCast_dvd.2 h)) hp3l)
    (by
      rw [natAbs_minus]
      have hd6 : Nat.gcd m (p₃ + 1) ∣ 6 := gcd_dvd_six m (p₃ + 1) hm.ne' (by omega) (by omega)
        (fun ℓ hℓ h5 hℓm => not_dvd_succ p₃ ℓ h5 (hp3l ℓ hℓ h5 (dvd_mul_of_dvd_left hℓm _)))
      exact hpr_of _ r b (hd6.trans (by norm_num))
        (fun h => R.K2 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => f3.2.2.2.2 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => absurd (h.trans hd6) (by norm_num)))
  have hp3odd : Odd p₃ := hp3.odd_of_ne_two (by omega)
  have hm3m : 0 < p₃ * m := Nat.mul_pos hp3.pos hm
  have hgm₃ : Int.gcd r₃ ((p₃ * m : ℕ) : ℤ) ∣ p₃ * m :=
    Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)
  have hodd₃ : Odd (Int.gcd r₃ ((p₃ * m : ℕ) : ℤ) * b.natAbs) := hC1₃.1.mul hbodd
  have hc2 : Nat.Coprime 2 p₃ := Nat.coprime_two_left.2 hp3odd
  have hr₃4 : 4 ∣ p₃ * m → r₃ ≡ b [ZMOD 4] := fun h => by
    have hc : Nat.Coprime 4 p₃ := by simpa using Nat.Coprime.pow_left 2 hc2
    have h4m : 4 ∣ m := hc.dvd_of_dvd_mul_left h
    exact (Int.ModEq.of_dvd (by exact_mod_cast h4m) hr₃m).trans (f4.2.2 h4m)
  have hr₃2 : 2 ∣ p₃ * m → r₃ ≡ b [ZMOD 2] := fun h => by
    have h2m : 2 ∣ m := hc2.dvd_of_dvd_mul_left h
    exact (Int.ModEq.of_dvd (by exact_mod_cast h2m) hr₃m).trans (R.K2 h2m)
  obtain ⟨r₄, hr₄m, hr₄p, hg₄, hlam₄, hC1₄, hC2₄⟩ := p246b_ab1_extend (-1) b (Or.inr rfl) hb (p₃ * m)
    hm3m r₃ hC1₃ hC2₃ p₄ hp4 hp4m
    (hpg_minus _ _ (p₃ * m) p₄ hgm₃ hodd₃ (fun _ => by omega) hp4l)
    (by
      rw [natAbs_minus]
      have hd4 : Nat.gcd (p₃ * m) (p₄ + 1) ∣ 4 := gcd_dvd_four (p₃ * m) (p₄ + 1) hm3m.ne' (by omega)
        (by omega) (fun ℓ hℓ h5 hℓm => not_dvd_succ p₄ ℓ h5 (hp4l ℓ hℓ h5 (dvd_mul_of_dvd_left hℓm _)))
      exact hpr_of _ r₃ b (hd4.trans (by norm_num))
        (fun h => hr₃2 (h.trans (Nat.gcd_dvd_left _ _)))
        (fun h => absurd (h.trans hd4) (by norm_num))
        (fun h => hr₃4 (h.trans (Nat.gcd_dvd_left _ _))))
  have hmle : m ≤ p₃ * m := Nat.le_mul_of_pos_left m hp3.pos
  have hcop3 : Nat.Coprime p₃ (m * b.natAbs) :=
    Nat.Coprime.mul_right (coprime_big p₃ m hp3 hm (by omega)) (coprime_big p₃ _ hp3 hbn (by omega))
  have hcop4 : Nat.Coprime p₄ (m * b.natAbs) :=
    Nat.Coprime.mul_right (coprime_big p₄ m hp4 hm (by omega)) (coprime_big p₄ _ hp4 hbn (by omega))
  have hp3le : p₃ ≤ p₃ * m := Nat.le_mul_of_pos_right p₃ hm
  have hcop43 : Nat.Coprime p₄ p₃ := coprime_big p₄ p₃ hp4 hp3.pos (by omega)
  have e : p₄ * p₃ * m = p₄ * (p₃ * m) := Nat.mul_assoc _ _ _
  have hr₄m' : r₄ ≡ r [ZMOD m] :=
    (Int.ModEq.of_dvd (by exact_mod_cast Dvd.intro_left p₃ rfl) hr₄m).trans hr₃m
  have hr₄p3 : r₄ ≡ 0 [ZMOD p₃] :=
    (Int.ModEq.of_dvd (by exact_mod_cast Dvd.intro m rfl) hr₄m).trans hr₃p
  have hr₄pp : r₄ ≡ 0 [ZMOD ((p₄ * p₃ : ℕ) : ℤ)] := by
    have h1 : (p₄ : ℤ) ∣ r₄ := Int.modEq_zero_iff_dvd.1 hr₄p
    have h2 : (p₃ : ℤ) ∣ r₄ := Int.modEq_zero_iff_dvd.1 hr₄p3
    have hcc : IsCoprime (p₄ : ℤ) (p₃ : ℤ) := Nat.isCoprime_iff_coprime.2 hcop43
    refine Int.modEq_zero_iff_dvd.2 ?_
    push_cast
    exact hcc.mul_dvd h1 h2
  have hgcd'' : Int.gcd r₄ ((p₄ * p₃ * m : ℕ) : ℤ) = p₄ * p₃ * Int.gcd r m := by
    rw [e, hg₄, hg₃]; ring
  have a1 : p₄ % 3 = 1 := by omega
  have a2 : p₃ % 3 = 2 := by omega
  have a3 : p₄ % 4 = 3 := by omega
  have a4 : p₃ % 4 = 1 := by omega
  have hP3 : ((p₄ * p₃ : ℕ) : ℤ) ≡ 2 [ZMOD 3] := by
    have h : (p₄ * p₃) % 3 = 2 := by rw [Nat.mul_mod, a1, a2]
    generalize p₄ * p₃ = P at h ⊢
    unfold Int.ModEq; omega
  have hP4 : ((p₄ * p₃ : ℕ) : ℤ) ≡ 3 [ZMOD 4] := by
    have h : (p₄ * p₃) % 4 = 3 := by rw [Nat.mul_mod, a3, a4]
    generalize p₄ * p₃ = P at h ⊢
    unfold Int.ModEq; omega
  obtain ⟨hc, t, ht, hst⟩ := p246b_ab1_final (-1) b (Or.inr rfl) hb m hm r ρ μ R.hμ R.hrρ R.hmμ
    (p₄ * p₃) (Nat.mul_pos hp4.pos hp3.pos) ((hp4.odd_of_ne_two (by omega)).mul hp3odd) r₄ hr₄m'
    hgcd'' (by rw [e]; exact hC1₄) (by rw [e]; exact hC2₄) 1 (Or.inl (Int.ModEq.refl _)) 2 3
    (Or.inr rfl) (Or.inr rfl) hP3 hP4
    (fun h => by rw [mul_one]; exact f3.2.2.2.1 h) (fun h => by rw [mul_one]; exact f4.2.1 h)
    (fun _ => by rw [mul_one]; exact f3.2.2.1) (fun _ => by rw [mul_one]; exact f4.1)
  refine ⟨p₄ * p₃, r₄, Nat.mul_pos hp4.pos hp3.pos,
    (Nat.squarefree_mul hcop43).2 ⟨hp4.squarefree, hp3.squarefree⟩, Nat.Coprime.mul hcop4 hcop3, ?_,
    hr₄m', hr₄pp, hc, ?_, t, ht, hst⟩
  · rw [Nat.primeFactors_mul hp4.ne_zero hp3.ne_zero, hp4.primeFactors, hp3.primeFactors]
    exact (Finset.card_union_le _ _).trans (by simp)
  · rw [← Nat.cast_mul]; exact hgcd''

end P262AB1RM

open LarsenShiftedCarmichael P262AB1RM in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_red_minus (b : ℤ) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsABCompatible (-1) b r m) :
    ∃ (P₀ : ℕ) (r' : ℤ), 0 < P₀ ∧ Squarefree P₀ ∧ Nat.Coprime P₀ (m * b.natAbs) ∧
      P₀.primeFactors.card ≤ 2 ∧
      r' ≡ r [ZMOD m] ∧ r' ≡ 0 [ZMOD P₀] ∧ IsABCompatible (-1) b r' (P₀ * m) ∧
      Int.gcd r' (P₀ * m) = P₀ * Int.gcd r m ∧ ∃ t : ℤ, ABClass (-1) b r' (P₀ * m) t ∧ ABStar (-1) t := by
  obtain ⟨ρ, μ, hμpos, hrρ, hmμ, -, C1, C2, K1, K0, K5, K4, K2, K7, K9, K10, K11, C3a, C3b, -⟩ :=
    p246b_ab1_resid (-1) b (Or.inr rfl) hb m hm r hr
  have R : Res b m r ρ μ :=
    ⟨hμpos, hrρ, hmμ, C1, C2, K1, K0, K5, K4, K2, K7, K9, K10, K11, C3a rfl, C3b rfl⟩
  have hbn : 0 < b.natAbs := Int.natAbs_pos.2 (by rintro rfl; simp at hb)
  obtain ⟨p₃, hp3, hp3N, hp3K, hp3l⟩ := p246b_ab1_dir 36 5 (m * b.natAbs) 1 (by norm_num) kp36
    (by norm_num) (Nat.mul_pos hm hbn).ne' (Or.inl rfl) (m + b.natAbs + 1)
  obtain ⟨p₄, hp4, hp4N, hp4K, hp4l⟩ := p246b_ab1_dir 24 19 (p₃ * m * b.natAbs) 1 (by norm_num) kp24
    (by norm_num) (Nat.mul_pos (Nat.mul_pos hp3.pos hm) hbn).ne' (Or.inl rfl) (p₃ * m + b.natAbs + 1)
  have hp3K' : p₃ % 36 = 5 := by omega
  have hp4K' : p₄ % 24 = 19 := by omega
  have hmle : m ≤ p₃ * m := Nat.le_mul_of_pos_left m hp3.pos
  have hp4l' : ∀ ℓ : ℕ, ℓ.Prime → 5 ≤ ℓ → ℓ ∣ m * b.natAbs → p₄ % ℓ = 1 := fun ℓ hℓ h5 hd =>
    hp4l ℓ hℓ h5 (hd.trans ⟨p₃, by ring⟩)
  by_cases h3 : Good3 b m r ρ μ <;> by_cases h4 : Good4 b m r ρ μ
  · exact branch_none b hb m hm r ρ μ R h3 h4
  · exact branch4 b hb m hm r ρ μ R h3 h4 p₄ hp4 hp4K' (by omega) hp4l'
  · exact branch3 b hb m hm r ρ μ R h3 h4 p₃ hp3 hp3K' hp3N hp3l
  · exact branch34 b hb m hm r ρ μ R h3 h4 p₃ hp3 hp3K' hp3N hp3l p₄ hp4 hp4K' hp4N hp4l
