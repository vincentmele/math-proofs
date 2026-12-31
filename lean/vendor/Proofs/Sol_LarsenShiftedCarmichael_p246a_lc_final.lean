/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246a_lc_final`, Prove2Me theorem bcc1b727-90d5-573f-8706-ec9b933ca502
  https://prove2.me/theorems/bcc1b727-90d5-573f-8706-ec9b933ca502
Submission 755000b3-a6c7-40e3-970a-e36658d2aae3 by vincentmele,
  submitted 2026-12-30 19:26 UTC, accepted 2026-12-30 19:29 UTC.
Statement by vincentmele, published 2026-12-30 19:11 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:29 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_final`;
  5 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC
import Theorems.Thm_LarsenShiftedCarmichael_p246a_lc_class

namespace P261F
open LarsenShiftedCarmichael

private lemma lam_dvd_iff (M L : ℕ) :
    lambdaA (-1) M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, p + 1 ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    constructor
    · intro h
      refine ⟨fun h1 => absurd h1 hM, fun p hp => ?_⟩
      have := h p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rwa [e] at this
    · rintro ⟨-, h⟩ p hp
      have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
      rw [e]; exact h p hp

private lemma lam_even {n : ℕ} (hn : Odd n) : 2 ∣ lambdaA (-1) n := by
  by_cases h1 : n = 1
  · subst h1; simp [lambdaA]
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by rintro rfl; simp at hn⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even n := even_iff_two_dvd.2 hpn
      exact (Nat.not_even_iff_odd.2 hn) this
    have h2 : 2 ∣ p + 1 := by obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2; exact ⟨j + 1, by omega⟩
    exact h2.trans (((lam_dvd_iff n _).1 dvd_rfl).2 p hpf)

private lemma lam_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    lambdaA (-1) (a * b) = Nat.lcm (lambdaA (-1) a) (lambdaA (-1) b) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hab : Odd (a * b) := ha.mul hb
  apply Nat.dvd_antisymm
  · refine (lam_dvd_iff _ _).2 ⟨fun h => ?_, fun p hp => ?_⟩
    · have : a = 1 := Nat.eq_one_of_mul_eq_one_right h
      subst this
      exact (lam_even ha).trans (Nat.dvd_lcm_left _ _)
    · rw [Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact (((lam_dvd_iff a _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_left _ _)
      · exact (((lam_dvd_iff b _).1 dvd_rfl).2 p hp).trans (Nat.dvd_lcm_right _ _)
  · apply Nat.lcm_dvd
    · refine (lam_dvd_iff _ _).2 ⟨fun _ => lam_even hab, fun p hp => ?_⟩
      exact ((lam_dvd_iff _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_left _ hp)
    · refine (lam_dvd_iff _ _).2 ⟨fun _ => lam_even hab, fun p hp => ?_⟩
      exact ((lam_dvd_iff _ _).1 dvd_rfl).2 p (by
        rw [Nat.primeFactors_mul ha0 hb0]; exact Finset.mem_union_right _ hp)


/-- Cancelling the common factor in `r' ≡ r (m)`. -/
private lemma cancel_g (g μ : ℕ) (hg : 0 < g) (P₀ : ℕ) (ρ' ρ : ℤ)
    (h : ((P₀ * g : ℕ) : ℤ) * ρ' ≡ (g : ℤ) * ρ [ZMOD ((g * μ : ℕ) : ℤ)]) :
    (P₀ : ℤ) * ρ' ≡ ρ [ZMOD (μ : ℤ)] := by
  have h1 := Int.modEq_iff_dvd.1 h
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have h2 : (g : ℤ) * (μ : ℤ) ∣ (g : ℤ) * (ρ - (P₀ : ℤ) * ρ') := by
    have e : (g : ℤ) * ρ - ((P₀ * g : ℕ) : ℤ) * ρ' = (g : ℤ) * (ρ - (P₀ : ℤ) * ρ') := by
      push_cast; ring
    rw [e] at h1
    push_cast at h1
    exact h1
  exact Int.modEq_iff_dvd.2 ((mul_dvd_mul_iff_left hg0).1 h2)


private lemma lam_pos (M : ℕ) : 0 < lambdaA (-1) M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    omega


end P261F

open LarsenShiftedCarmichael P261F in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_final (m : ℕ) (hm : 0 < m) (r : ℤ) (ρ : ℤ) (μ : ℕ) (hμpos : 0 < μ)
    (hrρ : r = (Int.gcd r m : ℤ) * ρ) (hmμ : m = Int.gcd r m * μ)
    (P₀ : ℕ) (hP0 : 0 < P₀) (r₁ : ℤ) (hr₁m : r₁ ≡ r [ZMOD m])
    (hcomp : IsLCCompatible r₁ (P₀ * m)) (hgcd : Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) = P₀ * Int.gcd r m)
    (a3 a4 : ℕ) (ha3 : a3 = 1 ∨ a3 = 2) (ha4 : a4 = 1 ∨ a4 = 3)
    (hP3 : P₀ % 3 = a3) (hP4 : P₀ % 4 = a4) (F3 F4 : Prop)
    (hl3 : 3 ∣ lambdaA (-1) (P₀ * Int.gcd r m) → 3 ∣ lambdaA (-1) (Int.gcd r m) ∨ F3)
    (hl4 : 4 ∣ lambdaA (-1) (P₀ * Int.gcd r m) → 4 ∣ lambdaA (-1) (Int.gcd r m) ∨ F4)
    (hA3 : (3 ∣ lambdaA (-1) (Int.gcd r m) ∨ F3) → (a3 * Int.gcd r m) % 3 = 2)
    (hB3 : 3 ∣ μ → ((a3 : ℤ) * ρ) % 3 = 1)
    (hA4 : (4 ∣ lambdaA (-1) (Int.gcd r m) ∨ F4) → (a4 * Int.gcd r m) % 4 = 3)
    (hB4 : 4 ∣ μ → ((a4 : ℤ) * ρ) % 4 = 1) :
    ∃ t : ℤ, LCClass r₁ (P₀ * m) t ∧ t ≡ 1 [ZMOD 12] := by
  set g := Int.gcd r m with hg
  have hgm : g ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
  set G := P₀ * g with hG
  have hGpos : 0 < G := Nat.mul_pos hP0 hgpos
  have hG0 : (G : ℤ) ≠ 0 := by exact_mod_cast hGpos.ne'
  have hm'G : (P₀ * m) / G = μ := by
    have : P₀ * m = G * μ := by rw [hG]; nth_rewrite 1 [hmμ]; ring
    rw [this]; exact Nat.mul_div_cancel_left _ hGpos
  unfold IsLCCompatible at hcomp
  rw [hgcd] at hcomp
  obtain ⟨hGsq, hGcop, hC2, hC3⟩ := hcomp
  have hGodd : Odd G := Nat.coprime_two_right.1
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) hGcop)
  have hGlam : Nat.Coprime G (lambdaA (-1) G) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hGcop
  set lam := lambdaA (-1) G with hlam
  have hGr' : (G : ℤ) ∣ r₁ := by
    have : (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) : ℤ) ∣ r₁ := Int.gcd_dvd_left _ _
    rw [hgcd] at this; exact this
  obtain ⟨ρ₁, hr₁eq⟩ := hGr'
  have hρ₁μ : Int.gcd ρ₁ μ = 1 := by
    have hpos : 0 < Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) := by rw [hgcd]; exact hGpos
    have := Int.gcd_div_gcd_div_gcd hpos
    rw [hgcd] at this
    have e1 : r₁ / (G : ℤ) = ρ₁ := by rw [hr₁eq]; exact Int.mul_ediv_cancel_left _ hG0
    have e2 : ((P₀ * m : ℕ) : ℤ) / (G : ℤ) = (μ : ℤ) := by
      rw [← hm'G]; exact (Int.natCast_div _ _).symm
    rw [e1, e2] at this
    exact this
  -- the relation  P₀ ρ₁ ≡ ρ  (mod μ)
  have hkey : (P₀ : ℤ) * ρ₁ ≡ ρ [ZMOD (μ : ℤ)] := by
    refine cancel_g g μ hgpos P₀ ρ₁ ρ ?_
    have h1 := hr₁m
    have hGcast : (G : ℤ) = (P₀ : ℤ) * g := by rw [hG]; push_cast; ring
    rw [hr₁eq, hrρ, hmμ, hGcast] at h1
    push_cast at h1 ⊢
    exact h1
  have hlam_even : 2 ∣ lam := lam_even hGodd
  have hlampos : 0 < lam := lam_pos G
  have e1 : r₁ / (G : ℤ) = ρ₁ := by rw [hr₁eq]; exact Int.mul_ediv_cancel_left _ hG0
  have hkey3 : 3 ∣ μ → (a3 : ℤ) * ρ₁ % 3 = ρ % 3 := by
    intro h3
    have h1 := Int.ModEq.of_dvd (by exact_mod_cast h3 : (3 : ℤ) ∣ (μ : ℤ)) hkey
    have e : ((P₀ : ℤ) * ρ₁) % 3 = ((a3 : ℤ) * ρ₁) % 3 := by
      have hq : (P₀ : ℤ) = (a3 : ℤ) + 3 * ((P₀ : ℤ) / 3) := by omega
      rw [hq, show ((a3 : ℤ) + 3 * ((P₀ : ℤ) / 3)) * ρ₁ = (a3 : ℤ) * ρ₁ + 3 * (((P₀ : ℤ) / 3) * ρ₁) by ring]
      exact Int.add_mul_emod_self_left _ _ _
    unfold Int.ModEq at h1; omega
  have hkey4 : 4 ∣ μ → (a4 : ℤ) * ρ₁ % 4 = ρ % 4 := by
    intro h4
    have h1 := Int.ModEq.of_dvd (by exact_mod_cast h4 : (4 : ℤ) ∣ (μ : ℤ)) hkey
    have e : ((P₀ : ℤ) * ρ₁) % 4 = ((a4 : ℤ) * ρ₁) % 4 := by
      have hq : (P₀ : ℤ) = (a4 : ℤ) + 4 * ((P₀ : ℤ) / 4) := by omega
      rw [hq, show ((a4 : ℤ) + 4 * ((P₀ : ℤ) / 4)) * ρ₁ = (a4 : ℤ) * ρ₁ + 4 * (((P₀ : ℤ) / 4) * ρ₁) by ring]
      exact Int.add_mul_emod_self_left _ _ _
    unfold Int.ModEq at h1; omega
  have hB3' : 3 ∣ μ → ρ₁ ≡ 1 [ZMOD 3] := by
    intro h3
    have h := hkey3 h3
    have hb := hB3 h3
    unfold Int.ModEq
    rcases ha3 with rfl | rfl <;> push_cast at h hb <;> omega
  have hB4' : 4 ∣ μ → ρ₁ ≡ 1 [ZMOD 4] := by
    intro h4
    have h := hkey4 h4
    have hb := hB4 h4
    unfold Int.ModEq
    rcases ha4 with rfl | rfl <;> push_cast at h hb <;> omega
  have hA3' : 3 ∣ lam → (G : ℤ) ≡ 2 [ZMOD 3] := by
    intro h3
    have h := hA3 (hl3 h3)
    unfold Int.ModEq
    rcases ha3 with rfl | rfl
    · have e : G % 3 = (1 * g) % 3 := by rw [hG, Nat.mul_mod, hP3]; omega
      omega
    · have e : G % 3 = (2 * g) % 3 := by rw [hG, Nat.mul_mod, hP3]; omega
      omega
  have hA4' : 4 ∣ lam → (G : ℤ) ≡ 3 [ZMOD 4] := by
    intro h4
    have h := hA4 (hl4 h4)
    unfold Int.ModEq
    rcases ha4 with rfl | rfl
    · have e : G % 4 = (1 * g) % 4 := by rw [hG, Nat.mul_mod, hP4]; omega
      omega
    · have e : G % 4 = (3 * g) % 4 := by rw [hG, Nat.mul_mod, hP4]; omega
      omega
  have hC2' : ((Nat.gcd μ lam : ℕ) : ℤ) ∣ (G : ℤ) * ρ₁ + 1 := by
    have hμm : μ ∣ P₀ * m := ⟨P₀ * g, by rw [hmμ]; ring⟩
    have h1 : Nat.gcd μ lam ∣ Nat.gcd lam (P₀ * m) :=
      Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hμm)
    have h2 := (Int.natCast_dvd_natCast.2 h1).trans hC2
    rw [hr₁eq] at h2
    exact h2
  obtain ⟨t, ht1, ht2, ht3⟩ := p246a_lc_class G μ lam ρ₁ hμpos hlampos hGlam hGodd hlam_even hρ₁μ
    hC2' hB3' hB4' hA3' hA4'
  refine ⟨t, ?_, ht3⟩
  unfold LCClass
  rw [hgcd, hm'G, e1]
  exact ⟨ht1, ht2⟩
