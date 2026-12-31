/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246b_ab1_resid`, Prove2Me theorem c6ac83bf-252f-5ac0-ba9f-3d97d6f4504c
  https://prove2.me/theorems/c6ac83bf-252f-5ac0-ba9f-3d97d6f4504c
Submission 0eed3524-6b91-489d-81bd-84dc30a54a78 by vincentmele,
  submitted 2026-12-31 02:46 UTC, accepted 2026-12-31 02:48 UTC.
Statement by vincentmele, published 2026-12-31 02:33 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-31 02:48 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_resid`;
  3 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelAB

namespace P262AB1R
open LarsenShiftedCarmichael

private lemma lam_dvd_iff (a : ℤ) (M L : ℕ) :
    lambdaA a M ∣ L ↔ (M = 1 → 2 ∣ L) ∧ ∀ p ∈ M.primeFactors, ((p : ℤ) - a).natAbs ∣ L := by
  unfold lambdaA
  by_cases hM : M = 1
  · subst hM; simp
  · simp only [if_neg hM, Finset.lcm_dvd_iff]
    exact ⟨fun h => ⟨fun h1 => absurd h1 hM, h⟩, fun h => h.2⟩

private lemma lam_even (a : ℤ) (ha : a = 1 ∨ a = -1) {n : ℕ} (hn : Odd n) : 2 ∣ lambdaA a n := by
  by_cases h1 : n = 1
  · subst h1; simp [lambdaA]
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, by rintro rfl; simp at hn⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even n := even_iff_two_dvd.2 hpn
      exact (Nat.not_even_iff_odd.2 hn) this
    have hpo : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
    have h2 : 2 ∣ ((p : ℤ) - a).natAbs := by rcases ha with rfl | rfl <;> omega
    exact h2.trans (((lam_dvd_iff a n _).1 dvd_rfl).2 p hpf)

private lemma igcd (b : ℤ) (n : ℕ) : Int.gcd b n = Nat.gcd b.natAbs n := by
  unfold Int.gcd; rw [Int.natAbs_natCast]

end P262AB1R

open LarsenShiftedCarmichael P262AB1R in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246b_ab1_resid (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : Odd b) (m : ℕ) (hm : 0 < m) (r : ℤ)
    (hr : IsABCompatible a b r m) :
    ∃ (ρ : ℤ) (μ : ℕ), 0 < μ ∧ r = (Int.gcd r m : ℤ) * ρ ∧ m = Int.gcd r m * μ ∧ Int.gcd ρ μ = 1 ∧
      (Odd (Int.gcd r m) ∧ Squarefree (Int.gcd r m) ∧ Int.gcd b (Int.gcd r m) = 1 ∧
        Nat.Coprime (Int.gcd r m) (lambdaA a (Int.gcd r m)) ∧ Int.gcd b (lambdaA a (Int.gcd r m)) = 1) ∧
      ((Nat.gcd (lambdaA a (Int.gcd r m)) m : ℕ) : ℤ) ∣ r - b ∧
      (3 ∣ lambdaA a (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m ∧ ¬ (3 : ℤ) ∣ b) ∧
      ¬ (3 ∣ Int.gcd r m ∧ (3 : ℤ) ∣ b) ∧
      (3 ∣ lambdaA a (Int.gcd r m) → 3 ∣ m → r ≡ b [ZMOD 3]) ∧
      (4 ∣ lambdaA a (Int.gcd r m) → 4 ∣ m → r ≡ b [ZMOD 4]) ∧
      (2 ∣ m → r ≡ b [ZMOD 2]) ∧
      (3 ∣ μ → ¬ (3 : ℤ) ∣ ρ) ∧ (2 ∣ μ → ¬ (2 : ℤ) ∣ ρ) ∧ (4 ∣ m → 4 ∣ μ) ∧
      (3 ∣ m → 3 ∣ Int.gcd r m ∨ 3 ∣ μ) ∧
      (a = -1 → (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ρ ≡ 1 [ZMOD 4]) ∧
      (a = -1 → ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ → ρ ≡ 1 [ZMOD 3]) ∧
      (a = 1 → (4 ∣ m ∧ ¬ (4 : ℤ) ∣ r - b) → ((3 : ℤ) ∣ b ∨ (3 ∣ m ∧ ¬ (3 : ℤ) ∣ r - b)) → 3 ∣ μ →
        (ρ ≡ 1 [ZMOD 12] ∨ ρ ≡ 11 [ZMOD 12])) := by
  unfold IsABCompatible at hr
  set g := Int.gcd r m with hg
  have hgm : g ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
  have hgr : (g : ℤ) ∣ r := Int.gcd_dvd_left r m
  obtain ⟨hgodd, hGsq, hbg, hglam, hblam, hC2, hC3m, hC3p⟩ := hr
  obtain ⟨μ, hμ⟩ := hgm
  obtain ⟨ρ, hρ⟩ := hgr
  have hμpos : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · rw [h] at hμ; omega
    · exact h
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have e1 : r / (g : ℤ) = ρ := by rw [hρ]; exact Int.mul_ediv_cancel_left _ hg0
  have e3 : m / g = μ := by rw [hμ]; exact Nat.mul_div_cancel_left _ hgpos
  have hρμ : Int.gcd ρ μ = 1 := by
    have hpos : 0 < Int.gcd r (m : ℤ) := hgpos
    have := Int.gcd_div_gcd_div_gcd hpos
    have e2 : (m : ℤ) / (Int.gcd r (m : ℤ) : ℤ) = (μ : ℤ) := by
      rw [← hg, hμ]; push_cast; exact Int.mul_ediv_cancel_left _ hg0
    rw [← hg] at this
    rw [e1] at this
    rw [← hg] at e2
    rw [e2] at this
    exact this
  have hbg' : Nat.Coprime b.natAbs g := by have h := hbg; rw [igcd] at h; exact h
  have hbl' : Nat.Coprime b.natAbs (lambdaA a g) := by have h := hblam; rw [igcd] at h; exact h
  have hl2 : 2 ∣ lambdaA a g := lam_even a ha hgodd
  refine ⟨ρ, μ, hμpos, hρ, hμ, hρμ, ⟨hgodd, hGsq, hbg, hglam, hblam⟩, hC2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h3
    refine ⟨fun h3g => ?_, fun h3b => ?_⟩
    · have : 3 ∣ Nat.gcd g (lambdaA a g) := Nat.dvd_gcd h3g h3
      rw [Nat.Coprime.gcd_eq_one hglam] at this
      omega
    · have h3b' : 3 ∣ b.natAbs := Int.natCast_dvd.1 h3b
      have : 3 ∣ Nat.gcd b.natAbs (lambdaA a g) := Nat.dvd_gcd h3b' h3
      rw [Nat.Coprime.gcd_eq_one hbl'] at this
      omega
  · rintro ⟨h3g, h3b⟩
    have h3b' : 3 ∣ b.natAbs := Int.natCast_dvd.1 h3b
    have : 3 ∣ Nat.gcd b.natAbs g := Nat.dvd_gcd h3b' h3g
    rw [Nat.Coprime.gcd_eq_one hbg'] at this
    omega
  · intro h3 h3m
    have : (3 : ℤ) ∣ ((Nat.gcd (lambdaA a g) m : ℕ) : ℤ) := by
      exact_mod_cast Nat.dvd_gcd h3 h3m
    exact (Int.modEq_iff_dvd.2 (this.trans hC2)).symm
  · intro h4 h4m
    have : (4 : ℤ) ∣ ((Nat.gcd (lambdaA a g) m : ℕ) : ℤ) := by
      exact_mod_cast Nat.dvd_gcd h4 h4m
    exact (Int.modEq_iff_dvd.2 (this.trans hC2)).symm
  · intro h2m
    have : (2 : ℤ) ∣ ((Nat.gcd (lambdaA a g) m : ℕ) : ℤ) := by
      exact_mod_cast Nat.dvd_gcd hl2 h2m
    exact (Int.modEq_iff_dvd.2 (this.trans hC2)).symm
  · intro h3 h0
    have : 3 ∣ Int.gcd ρ μ := Int.dvd_gcd h0 (by exact_mod_cast h3)
    rw [hρμ] at this; omega
  · intro h2 h0
    have : 2 ∣ Int.gcd ρ μ := Int.dvd_gcd h0 (by exact_mod_cast h2)
    rw [hρμ] at this; omega
  · intro h4m
    rw [hμ] at h4m
    have h4c : Nat.Coprime 4 g := by
      have : Nat.Coprime 2 g := Nat.coprime_two_left.2 hgodd
      simpa using Nat.Coprime.pow_left 2 this
    exact h4c.dvd_of_dvd_mul_left h4m
  · intro h3m
    rw [hμ] at h3m
    exact (Nat.Prime.dvd_mul Nat.prime_three).1 h3m
  · intro ha1 hN4
    have := (hC3m ha1).1 hN4
    rwa [e1] at this
  · intro ha1 hN3 h3
    have := (hC3m ha1).2 hN3 (by rw [e3]; exact h3)
    rwa [e1] at this
  · intro ha1 hN4 hN3 h3
    have := hC3p ha1 hN4 hN3 (by rw [e3]; exact h3)
    rw [e1] at this
    exact this
