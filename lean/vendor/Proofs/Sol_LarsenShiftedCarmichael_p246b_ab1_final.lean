/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_final`, Prove2Me theorem e22c1a7c-0759-5d67-827f-c6b0b10886e1
  https://prove2.me/theorems/e22c1a7c-0759-5d67-827f-c6b0b10886e1
Submission 89aa5c7d-cba0-41aa-a455-3dce0493d084 by vincentmele,
  submitted 2026-12-31 02:54 UTC, accepted 2026-12-31 02:57 UTC.
Statement by vincentmele, published 2026-12-31 02:36 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:57 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_final`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Theorems.Thm_LarsenShiftedCarmichael_p246b_ab1_class

namespace P262AB1F
open LarsenShiftedCarmichael

private lemma natAbs_ne_zero (a : ℤ) (ha : a = 1 ∨ a = -1) {p : ℕ} (hp : p.Prime) : ((p : ℤ) - a).natAbs ≠ 0 := by
  have := hp.two_le
  rcases ha with rfl | rfl <;> omega

private lemma lam_pos (a : ℤ) (ha : a = 1 ∨ a = -1) (M : ℕ) : 0 < lambdaA a M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    exact natAbs_ne_zero a ha (Nat.prime_of_mem_primeFactors hp) hp0

private lemma star_odd (a e : ℤ) (he : ABStar a e) : Odd e := by
  rcases he with h | ⟨-, h⟩
  · unfold Int.ModEq at h; exact Int.odd_iff.2 (by omega)
  · unfold Int.ModEq at h; exact Int.odd_iff.2 (by omega)

end P262AB1F

open LarsenShiftedCarmichael P262AB1F in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_final (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r ρ : ℤ) (μ : ℕ)
    (hμ : 0 < μ) (hrρ : r = (Int.gcd r m : ℤ) * ρ) (hmμ : m = Int.gcd r m * μ)
    (P₀ : ℕ) (hP₀ : 0 < P₀) (hP₀odd : Odd P₀) (r₁ : ℤ) (hr₁ : r₁ ≡ r [ZMOD m])
    (hgcd : Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) = P₀ * Int.gcd r m)
    (hC1 : Odd (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ)) ∧ Squarefree (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ)) ∧
        Int.gcd b (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ)) = 1 ∧
        Nat.Coprime (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ)) (lambdaA a (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ))) ∧
        Int.gcd b (lambdaA a (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ))) = 1)
    (hC2 : ((Nat.gcd (lambdaA a (Int.gcd r₁ ((P₀ * m : ℕ) : ℤ))) (P₀ * m) : ℕ) : ℤ) ∣ r₁ - b)
    (e : ℤ) (he : ABStar a e) (c3 c4 : ℤ) (hc3 : c3 = 1 ∨ c3 = 2) (hc4 : c4 = 1 ∨ c4 = 3)
    (hP3 : (P₀ : ℤ) ≡ c3 [ZMOD 3]) (hP4 : (P₀ : ℤ) ≡ c4 [ZMOD 4])
    (hB3 : 3 ∣ μ → ρ ≡ c3 * e [ZMOD 3]) (hB4 : 4 ∣ μ → ρ ≡ c4 * e [ZMOD 4])
    (hA3 : 3 ∣ lambdaA a (P₀ * Int.gcd r m) → c3 * (Int.gcd r m : ℤ) * e ≡ b [ZMOD 3])
    (hA4 : 4 ∣ lambdaA a (P₀ * Int.gcd r m) → c4 * (Int.gcd r m : ℤ) * e ≡ b [ZMOD 4]) :
    IsABCompatible a b r₁ (P₀ * m) ∧ ∃ t : ℤ, ABClass a b r₁ (P₀ * m) t ∧ ABStar a t := by
  unfold IsABCompatible ABClass
  set g := Int.gcd r m with hg
  have hgm : g ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  set g₁ := Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) with hg₁
  obtain ⟨hg₁odd, hg₁sq, hbg₁, hg₁lam, hbl₁⟩ := hC1
  have hgodd : Odd g := by
    have : g ∣ g₁ := by rw [hgcd]; exact dvd_mul_left _ _
    exact Odd.of_dvd_nat hg₁odd this
  have hg₁pos : 0 < g₁ := by rw [hgcd]; exact Nat.mul_pos hP₀ hgpos
  have hg₁0 : (g₁ : ℤ) ≠ 0 := by exact_mod_cast hg₁pos.ne'
  obtain ⟨ρ₁, hρ₁⟩ : (g₁ : ℤ) ∣ r₁ := Int.gcd_dvd_left _ _
  have hμ₁ : P₀ * m = g₁ * μ := by rw [hgcd, hmμ]; ring
  have hdiv : (P₀ * m) / g₁ = μ := by rw [hμ₁]; exact Nat.mul_div_cancel_left _ hg₁pos
  have hrdiv : r₁ / (g₁ : ℤ) = ρ₁ := by rw [hρ₁]; exact Int.mul_ediv_cancel_left _ hg₁0
  have hρ₁μ : Int.gcd ρ₁ μ = 1 := by
    have hpos : 0 < Int.gcd r₁ ((P₀ * m : ℕ) : ℤ) := hg₁pos
    have := Int.gcd_div_gcd_div_gcd hpos
    have e2 : ((P₀ * m : ℕ) : ℤ) / (g₁ : ℤ) = (μ : ℤ) := by
      rw [hμ₁]; push_cast; exact Int.mul_ediv_cancel_left _ hg₁0
    rw [← hg₁] at this
    rw [hrdiv, e2] at this
    exact this
  -- the congruence P₀ ρ₁ ≡ ρ (mod μ)
  have hcong : (P₀ : ℤ) * ρ₁ ≡ ρ [ZMOD μ] := by
    have h1 : (m : ℤ) ∣ r - r₁ := Int.modEq_iff_dvd.1 hr₁
    have e1 : r - r₁ = (g : ℤ) * (ρ - P₀ * ρ₁) := by
      have h' : r₁ = ((P₀ * g : ℕ) : ℤ) * ρ₁ := by rw [← hgcd]; exact hρ₁
      rw [h', hrρ]
      push_cast; ring
    have e2 : (m : ℤ) = (g : ℤ) * μ := by exact_mod_cast hmμ
    rw [e1, e2] at h1
    exact Int.modEq_iff_dvd.2 ((mul_dvd_mul_iff_left hg0).1 h1)
  have hμdvd : μ ∣ P₀ * m := ⟨g₁, by rw [hμ₁]; ring⟩
  have heo : Odd e := star_odd a e he
  have hlg : lambdaA a g₁ = lambdaA a (P₀ * g) := by rw [hgcd]
  -- the class
  obtain ⟨t, htμ, htl, ht12⟩ := p246b_ab1_class g₁ μ (lambdaA a g₁) ρ₁ b e hμ (lam_pos a ha g₁)
    hg₁lam hg₁odd hb heo hρ₁μ
    (by
      have hd : Nat.gcd μ (lambdaA a g₁) ∣ Nat.gcd (lambdaA a g₁) (P₀ * m) :=
        Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hμdvd)
      have hd' : ((Nat.gcd μ (lambdaA a g₁) : ℕ) : ℤ) ∣ ((Nat.gcd (lambdaA a g₁) (P₀ * m) : ℕ) : ℤ) := by
        exact_mod_cast hd
      have : (g₁ : ℤ) * ρ₁ - b = r₁ - b := by rw [hρ₁]
      rw [this]; exact hd'.trans hC2)
    (fun h3 => by
      have h1 : (P₀ : ℤ) * ρ₁ ≡ ρ [ZMOD 3] := Int.ModEq.of_dvd (by exact_mod_cast h3) hcong
      have h2 := (hP3.mul_right ρ₁).symm.trans h1
      have h4 := hB3 h3
      rcases hc3 with rfl | rfl <;> (unfold Int.ModEq at *; omega))
    (fun h4 => by
      have h1 : (P₀ : ℤ) * ρ₁ ≡ ρ [ZMOD 4] := Int.ModEq.of_dvd (by exact_mod_cast h4) hcong
      have h2 := (hP4.mul_right ρ₁).symm.trans h1
      have h5 := hB4 h4
      rcases hc4 with rfl | rfl <;> (unfold Int.ModEq at *; omega))
    (fun h3 => by
      have h1 := hA3 (by rw [← hlg]; exact h3)
      have h2 : (g₁ : ℤ) * e = (P₀ : ℤ) * ((g : ℤ) * e) := by rw [hgcd]; push_cast; ring
      have h5 : (P₀ : ℤ) * ((g : ℤ) * e) ≡ c3 * ((g : ℤ) * e) [ZMOD 3] := hP3.mul_right _
      rw [h2]
      refine h5.trans ?_
      have e3 : c3 * ((g : ℤ) * e) = c3 * (g : ℤ) * e := by ring
      rw [e3]; exact h1)
    (fun h4 => by
      have h1 := hA4 (by rw [← hlg]; exact h4)
      have h2 : (g₁ : ℤ) * e = (P₀ : ℤ) * ((g : ℤ) * e) := by rw [hgcd]; push_cast; ring
      have h5 : (P₀ : ℤ) * ((g : ℤ) * e) ≡ c4 * ((g : ℤ) * e) [ZMOD 4] := hP4.mul_right _
      rw [h2]
      refine h5.trans ?_
      have e3 : c4 * ((g : ℤ) * e) = c4 * (g : ℤ) * e := by ring
      rw [e3]; exact h1)
  have hstar : ABStar a t := by
    rcases he with h | ⟨h1, h⟩
    · exact Or.inl (ht12.trans h)
    · exact Or.inr ⟨h1, ht12.trans h⟩
  -- residues of ρ₁ from t
  have hρt : ∀ d : ℕ, d ∣ μ → ρ₁ ≡ t [ZMOD d] := fun d hd =>
    (Int.ModEq.of_dvd (by exact_mod_cast hd) htμ).symm
  have h4μ : 4 ∣ P₀ * m → 4 ∣ μ := by
    intro h
    have hc : Nat.Coprime 4 P₀ := by
      have : Nat.Coprime 2 P₀ := Nat.coprime_two_left.2 hP₀odd
      simpa using Nat.Coprime.pow_left 2 this
    have h4m : 4 ∣ m := hc.dvd_of_dvd_mul_left h
    rw [hmμ] at h4m
    have hc' : Nat.Coprime 4 g := by
      have : Nat.Coprime 2 g := Nat.coprime_two_left.2 hgodd
      simpa using Nat.Coprime.pow_left 2 this
    exact hc'.dvd_of_dvd_mul_left h4m
  refine ⟨?_, t, ?_, hstar⟩
  · rw [hdiv, hrdiv]
    refine ⟨hg₁odd, hg₁sq, hbg₁, hg₁lam, hbl₁, hC2, ?_, ?_⟩
    · intro ha1
      have he1 : t ≡ 1 [ZMOD 12] := by
        rcases hstar with h | ⟨h1, -⟩
        · exact h
        · rw [ha1] at h1; norm_num at h1
      refine ⟨fun hN4 => ?_, fun _ h3 => ?_⟩
      · obtain ⟨hN4a, -⟩ := hN4
        have h1 := hρt 4 (h4μ hN4a)
        have h2 : t ≡ 1 [ZMOD 4] := Int.ModEq.of_dvd (by norm_num) he1
        exact h1.trans h2
      · have h1 := hρt 3 h3
        have h2 : t ≡ 1 [ZMOD 3] := Int.ModEq.of_dvd (by norm_num) he1
        exact h1.trans h2
    · intro _ hN4 _ h3
      obtain ⟨hN4a, -⟩ := hN4
      have h4 := h4μ hN4a
      have h12 : 12 ∣ μ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h4
      have h1 := hρt 12 h12
      rcases hstar with h | ⟨-, h⟩
      · exact Or.inl (h1.trans h)
      · exact Or.inr (h1.trans h)
  · rw [hdiv, hrdiv]
    exact ⟨htμ, htl⟩
