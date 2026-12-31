/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.ab_compat_minus_minus`, Prove2Me theorem c59f5c4c-d9de-5357-99f4-c3b75fe3dc7f
  https://prove2.me/theorems/c59f5c4c-d9de-5357-99f4-c3b75fe3dc7f
Submission 72262d3a-d9a3-4933-b7da-77132d510435 by vincentmele,
  submitted 2026-12-31 02:40 UTC, accepted 2026-12-31 02:42 UTC.
Statement by vincentmele, published 2026-12-31 02:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:42 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_compat_minus_minus`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace P262M
open LarsenShiftedCarmichael

private lemma lam_dvd_iff (a : ℤ) (M L : ℕ) :
    lambdaA a M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, ((p : ℤ) - a).natAbs ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    constructor
    · intro h; exact ⟨fun h1 => absurd h1 hM, h⟩
    · rintro ⟨-, h⟩; exact h

private lemma prod_modEq {q₀ : ℕ} {a₀ : ℤ} {N : ℕ} (hN : Squarefree N)
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ a₀ [ZMOD q₀]) :
    (N : ℤ) ≡ a₀ ^ N.primeFactors.card [ZMOD q₀] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have e : ((N : ℕ) : ZMod q₀) = ∏ p ∈ N.primeFactors, (p : ZMod q₀) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hN]
    rw [Nat.cast_prod]
  push_cast
  rw [e, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (h p hp)
  simpa using this

private lemma sqf_one {q : ℕ} {N : ℕ} (hN : Squarefree N)
    (h : ∀ p ∈ N.primeFactors, (p : ℤ) ≡ 1 [ZMOD q]) : (N : ℤ) ≡ 1 [ZMOD q] := by
  simpa using prod_modEq hN h

/-- `p + 1 ∣ λ₊(g)` for a prime `p ∣ g`. -/
private lemma p1_dvd_lam {g p : ℕ} (hp : p ∈ g.primeFactors) : p + 1 ∣ lambdaA (-1) g := by
  have := ((lam_dvd_iff (-1) g _).1 dvd_rfl).2 p hp
  have e : (((p : ℤ) - (-1)).natAbs) = p + 1 := by omega
  rwa [e] at this

/-- Setup shared by both directions: `r = g r'`, `m = g m'`, `(r', m') = 1`. -/
private lemma setup (m : ℕ) (hm : 0 < m) (r : ℤ) :
    ∃ m' : ℕ, ∃ r' : ℤ, 0 < Int.gcd r m ∧ m = Int.gcd r m * m' ∧ r = (Int.gcd r m : ℤ) * r' ∧
      m / Int.gcd r m = m' ∧ r / (Int.gcd r m : ℤ) = r' ∧ Int.gcd r' m' = 1 := by
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgr : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r m
  have hgpos : 0 < Int.gcd r m := Nat.pos_of_dvd_of_pos hgm hm
  have hgg := Int.gcd_div_gcd_div_gcd (i := r) (j := (m : ℤ)) (by simpa using hgpos)
  generalize hg : Int.gcd r m = g at hgm hgr hgpos hgg ⊢
  obtain ⟨m', hm'⟩ := hgm
  obtain ⟨r', hr'⟩ := hgr
  have e2 : m / g = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hgpos
  have e3 : r / (g : ℤ) = r' := by
    rw [hr']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')
  refine ⟨m', r', hgpos, hm', hr', e2, e3, ?_⟩
  have e : (m : ℤ) / (g : ℤ) = (m' : ℤ) := by
    rw [← e2]; exact (Int.natCast_div _ _)
  rw [e, e3] at hgg
  exact hgg

private lemma g1_facts {g : ℕ} (hsq : Squarefree g) (hcop : Nat.Coprime g (lambdaA (-1) g)) (h3g : 3 ∣ g) :
    ∃ g₁ : ℕ, g = 3 * g₁ ∧ ¬ 3 ∣ g₁ ∧ (g₁ : ℤ) ≡ 1 [ZMOD 3] := by
  obtain ⟨g₁, hg₁⟩ := h3g
  have hsq1 : Squarefree g₁ := Squarefree.squarefree_of_dvd ⟨3, by rw [hg₁]; ring⟩ hsq
  have h31 : ¬ 3 ∣ g₁ := by
    rintro ⟨k, hk⟩
    have : 3 * 3 ∣ g := ⟨k, by rw [hg₁, hk]; ring⟩
    exact absurd (hsq 3 this) (by norm_num)
  have hall : ∀ p ∈ g₁.primeFactors, (p : ℤ) ≡ 1 [ZMOD 3] := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpg : p ∈ g.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hpp, hpd.trans ⟨3, by rw [hg₁]; ring⟩, hsq.ne_zero⟩
    have hp3 : ¬ 3 ∣ p := fun h => h31 (by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 h
      rw [this]; exact hpd)
    by_contra hne
    have h3p1 : 3 ∣ p + 1 := by
      rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
      · exact absurd (Nat.dvd_of_mod_eq_zero h) hp3
      · exfalso; apply hne; unfold Int.ModEq; omega
      · omega
    have h3lam : 3 ∣ lambdaA (-1) g := h3p1.trans (p1_dvd_lam hpg)
    have h1 : 3 ∣ Nat.gcd g (lambdaA (-1) g) := Nat.dvd_gcd ⟨g₁, hg₁⟩ h3lam
    have h2 := Nat.Coprime.gcd_eq_one hcop
    rw [h2] at h1
    omega
  exact ⟨g₁, hg₁, h31, sqf_one hsq1 hall⟩

end P262M

open LarsenShiftedCarmichael P262M in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_ab_compat_minus_minus (m : ℕ) (hm : 0 < m) (r : ℤ) :
    IsABCompatible (-1) (-1) r m ↔ IsLCCompatible r m := by
  obtain ⟨m', r', hgpos, hm', hr', e2, e3, hcopr⟩ := setup m hm r
  have hgr : ((Int.gcd r m : ℕ) : ℤ) ∣ r := Int.gcd_dvd_left r m
  unfold IsABCompatible IsLCCompatible
  set g := Int.gcd r m with hg
  have hne : (-1 : ℤ) ≠ 1 := by norm_num
  have hcop4g : ∀ (hodd : Odd g), Nat.Coprime 4 g := by
    intro hodd
    have : Nat.Coprime 2 g := Nat.coprime_two_left.2 hodd
    simpa using Nat.Coprime.pow_left 2 this
  constructor
  · rintro ⟨hodd, hsq, -, hcop, -, hC2, hC3, -⟩
    refine ⟨hsq, ?_, ?_, ?_⟩
    · exact Nat.Coprime.mul_right (Nat.coprime_two_right.2 hodd) hcop
    · simpa using hC2
    · intro h3g h9m
      obtain ⟨g₁, hg₁, h31, hg1mod⟩ := g1_facts hsq hcop h3g
      have h3m : 3 ∣ m := dvd_trans (by norm_num) h9m
      have h3m' : 3 ∣ m' := by
        have h9 : 9 ∣ 3 * (g₁ * m') := by
          have := h9m
          rw [hm', hg₁] at this
          rwa [mul_assoc] at this
        have h9' : 3 * 3 ∣ 3 * (g₁ * m') := by simpa using h9
        have h3' : 3 ∣ g₁ * m' := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 3) h9'
        have hc : Nat.Coprime 3 g₁ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h31
        exact Nat.Coprime.dvd_of_dvd_mul_left hc h3'
      have h3r : (3 : ℤ) ∣ r := dvd_trans (by exact_mod_cast h3g) hgr
      have hr3 := ((hC3 rfl).2 (Or.inr ⟨by exact_mod_cast h3m, by omega⟩)
        (by rw [e2]; exact h3m'))
      rw [e3] at hr3
      have hX : (g₁ : ℤ) * r' ≡ 1 * 1 [ZMOD 3] := hg1mod.mul hr3
      have hreq : r = 3 * ((g₁ : ℤ) * r') := by
        have := hr'
        rw [hg₁] at this
        push_cast at this
        linarith
      generalize (g₁ : ℤ) * r' = X at hX hreq
      unfold Int.ModEq at hX ⊢
      omega
  · rintro ⟨hsq, hcop2, hC2, hC3⟩
    have hodd : Odd g := Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) hcop2)
    have hcop : Nat.Coprime g (lambdaA (-1) g) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hcop2
    refine ⟨hodd, hsq, by simp, hcop, by simp, by simpa using hC2, ?_, fun h => absurd h hne⟩
    intro _
    rw [e2, e3]
    have hr1 : (g : ℤ) * r' = r := hr'.symm
    refine ⟨fun hN => ?_, fun hN h3 => ?_⟩
    · obtain ⟨h4m, h4r⟩ := hN
      have hp4 : ∀ p ∈ g.primeFactors, (p : ℤ) ≡ 1 [ZMOD 4] := by
        intro p hp
        have hpo : Odd p := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
        by_contra hne4
        have h4p : 4 ∣ p + 1 := by
          obtain ⟨j, hj⟩ := hpo
          rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
          · exfalso; apply hne4; unfold Int.ModEq; omega
          · omega
        have h4lam : 4 ∣ lambdaA (-1) g := h4p.trans (p1_dvd_lam hp)
        have h4g : 4 ∣ Nat.gcd (lambdaA (-1) g) m := Nat.dvd_gcd h4lam h4m
        have : (4 : ℤ) ∣ r + 1 := dvd_trans (by exact_mod_cast h4g) hC2
        apply h4r
        simpa using this
      have hg4 := sqf_one hsq hp4
      have h4m' : 4 ∣ m' := by
        rw [hm'] at h4m
        exact Nat.Coprime.dvd_of_dvd_mul_left (hcop4g hodd) h4m
      have hr'odd : ¬ (2 : ℤ) ∣ r' := by
        intro h2
        have := Int.dvd_coe_gcd h2 (show (2 : ℤ) ∣ (m' : ℤ) by exact_mod_cast dvd_trans (by norm_num) h4m')
        rw [hcopr] at this
        omega
      have hmod : (g : ℤ) * r' ≡ 1 * r' [ZMOD 4] := hg4.mul_right r'
      rw [hr1] at hmod
      unfold Int.ModEq at hmod ⊢
      have h4r' : ¬ (4 : ℤ) ∣ r + 1 := by intro h; apply h4r; simpa using h
      omega
    · have h3m' : 3 ∣ m' := h3
      have h3m : 3 ∣ m := by rw [hm']; exact Dvd.dvd.mul_left h3m' g
      rcases hN with h | ⟨-, h3r⟩
      · omega
      · by_cases h3g : 3 ∣ g
        · obtain ⟨g₁, hg₁, h31, hg1mod⟩ := g1_facts hsq hcop h3g
          have h9m : 9 ∣ m := by
            rw [hm', hg₁]
            obtain ⟨k, hk⟩ := h3m'
            exact ⟨g₁ * k, by rw [hk]; ring⟩
          have hr9 := hC3 h3g h9m
          have hreq : r = 3 * ((g₁ : ℤ) * r') := by
            have := hr'
            rw [hg₁] at this
            push_cast at this
            linarith
          have hX : (g₁ : ℤ) * r' ≡ 1 * r' [ZMOD 3] := hg1mod.mul_right r'
          generalize (g₁ : ℤ) * r' = X at hX hreq
          unfold Int.ModEq at hX hr9 ⊢
          omega
        · have hp3 : ∀ p ∈ g.primeFactors, (p : ℤ) ≡ 1 [ZMOD 3] := by
            intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hp3' : ¬ 3 ∣ p := fun h => h3g (by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 h
              rw [this]; exact Nat.dvd_of_mem_primeFactors hp)
            by_contra hne3
            have h3p : 3 ∣ p + 1 := by
              rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
              · exact absurd (Nat.dvd_of_mod_eq_zero h) hp3'
              · exfalso; apply hne3; unfold Int.ModEq; omega
              · omega
            have h3lam : 3 ∣ lambdaA (-1) g := h3p.trans (p1_dvd_lam hp)
            have h3g' : 3 ∣ Nat.gcd (lambdaA (-1) g) m := Nat.dvd_gcd h3lam h3m
            have : (3 : ℤ) ∣ r + 1 := dvd_trans (by exact_mod_cast h3g') hC2
            apply h3r
            simpa using this
          have hg3 := sqf_one hsq hp3
          have hr'3 : ¬ (3 : ℤ) ∣ r' := by
            intro h3
            have := Int.dvd_coe_gcd h3 (show (3 : ℤ) ∣ (m' : ℤ) by exact_mod_cast h3m')
            rw [hcopr] at this
            omega
          have hmod : (g : ℤ) * r' ≡ 1 * r' [ZMOD 3] := hg3.mul_right r'
          rw [hr1] at hmod
          unfold Int.ModEq at hmod ⊢
          have h3r' : ¬ (3 : ℤ) ∣ r + 1 := by intro h; apply h3r; simpa using h
          omega
