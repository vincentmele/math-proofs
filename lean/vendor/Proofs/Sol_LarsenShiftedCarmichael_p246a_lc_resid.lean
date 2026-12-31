/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246a_lc_resid`, Prove2Me theorem f7388733-82d2-50a2-a898-a28e5151f91c
  https://prove2.me/theorems/f7388733-82d2-50a2-a898-a28e5151f91c
Submission 861655b9-37e2-42a8-90ce-77ed3b0ff5c8 by vincentmele,
  submitted 2026-12-30 19:17 UTC, accepted 2026-12-30 19:20 UTC.
Statement by vincentmele, published 2026-12-30 19:09 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 19:20 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_resid`;
  8 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelLC

namespace P261D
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


private lemma lam_pos (M : ℕ) : 0 < lambdaA (-1) M := by
  unfold lambdaA
  split_ifs with h
  · norm_num
  · apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨p, hp, hp0⟩ := h0
    omega


/-- Congruent integers have the same gcd with the modulus. -/
private theorem gcd_congr_mod (x y : ℤ) (n : ℕ) (h : x ≡ y [ZMOD n]) : Int.gcd x n = Int.gcd y n := by
  have key : ∀ x y : ℤ, (n : ℤ) ∣ y - x → Int.gcd y n ∣ Int.gcd x n := by
    intro x y hxy
    have hy : ((Int.gcd y n : ℕ) : ℤ) ∣ y := Int.gcd_dvd_left y n
    have hn : ((Int.gcd y n : ℕ) : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right y n
    have h2 : ((Int.gcd y n : ℕ) : ℤ) ∣ x := by
      have : x = y - (y - x) := by ring
      rw [this]; exact dvd_sub hy (dvd_trans hn hxy)
    have h3 := Int.dvd_coe_gcd h2 hn
    exact_mod_cast h3
  have h1 : (n : ℤ) ∣ y - x := Int.modEq_iff_dvd.1 h
  have h1' : (n : ℤ) ∣ x - y := by
    have := dvd_neg.2 h1
    rwa [neg_sub] at this
  exact Nat.dvd_antisymm (key y x h1') (key x y h1)


private theorem gcd_lcm_distrib (a b c : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  have h1 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have h2 : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_right hc
  have h3 : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_right hc
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right hc) (Nat.lcm_ne_zero h2 h3)
  intro p
  rw [Nat.factorization_gcd h1 hc, Nat.factorization_lcm ha hb, Nat.factorization_lcm h2 h3,
    Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega


private lemma crt2 (a b : ℤ) (m n : ℕ) (h : a ≡ b [ZMOD (Nat.gcd m n : ℕ)]) :
    ∃ x : ℤ, x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  have hb := Nat.gcd_eq_gcd_ab m n
  refine ⟨a + (m : ℤ) * (Nat.gcdA m n * k), ?_, ?_⟩
  · exact Int.modEq_iff_dvd.2 ⟨-(Nat.gcdA m n * k), by ring⟩
  · exact Int.modEq_iff_dvd.2 ⟨Nat.gcdB m n * k, by linear_combination hk + k * hb⟩



private lemma sqf_mod_one {N k : ℕ} (hk : 2 ≤ k) (hN : Squarefree N)
    (h : ∀ ℓ ∈ N.primeFactors, ℓ % k = 1) : N % k = 1 := by
  have h1 : (N : ℤ) ≡ 1 ^ N.primeFactors.card [ZMOD k] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have e : ((N : ℕ) : ZMod k) = ∏ p ∈ N.primeFactors, (p : ZMod k) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hN]
      rw [Nat.cast_prod]
    push_cast
    rw [e, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    have : (p : ZMod k) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff' p 1 k, Nat.mod_eq_of_lt (by omega : 1 < k)]
      exact h p hp
    exact this
  rw [one_pow] at h1
  have h2 : (N : ℤ) % k = 1 := by
    unfold Int.ModEq at h1
    rw [h1]; exact Int.emod_eq_of_lt (by norm_num) (by omega)
  omega

end P261D

open LarsenShiftedCarmichael P261D in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246a_lc_resid (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsLCCompatible r m) :
    ∃ (ρ : ℤ) (μ : ℕ), 0 < μ ∧ r = (Int.gcd r m : ℤ) * ρ ∧ m = Int.gcd r m * μ ∧
      Int.gcd ρ μ = 1 ∧ Odd (Int.gcd r m) ∧
      (3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m) ∧
      (¬ 3 ∣ lambdaA (-1) (Int.gcd r m) → ¬ 3 ∣ Int.gcd r m → Int.gcd r m % 3 = 1) ∧
      (¬ 4 ∣ lambdaA (-1) (Int.gcd r m) → Int.gcd r m % 4 = 1) ∧
      (3 ∣ lambdaA (-1) (Int.gcd r m) → 3 ∣ m → r % 3 = 2) ∧
      (4 ∣ lambdaA (-1) (Int.gcd r m) → 4 ∣ m → r % 4 = 3) ∧
      (3 ∣ Int.gcd r m → 3 ∣ μ → ρ % 3 = 1) ∧
      (3 ∣ μ → ρ % 3 ≠ 0) ∧ (2 ∣ μ → ρ % 2 = 1) ∧ (4 ∣ m → 4 ∣ μ) ∧
      (3 ∣ m → 3 ∣ Int.gcd r m ∨ 3 ∣ μ) := by
  set g := Int.gcd r m with hg
  have hgm : g ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
  have hgr : (g : ℤ) ∣ r := Int.gcd_dvd_left r m
  obtain ⟨hGsq, hGcop, hC2, hC3⟩ := hr
  obtain ⟨μ, hμ⟩ := hgm
  obtain ⟨ρ, hρ⟩ := hgr
  have hμpos : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · rw [h] at hμ; omega
    · exact h
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hgodd : Odd g :=
    Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) hGcop)
  have hglam : Nat.Coprime g (lambdaA (-1) g) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hGcop
  have hρμ : Int.gcd ρ μ = 1 := by
    have hpos : 0 < Int.gcd r (m : ℤ) := hgpos
    have := Int.gcd_div_gcd_div_gcd hpos
    have e1 : r / (Int.gcd r (m : ℤ) : ℤ) = ρ := by
      rw [← hg, hρ]; exact Int.mul_ediv_cancel_left _ hg0
    have e2 : (m : ℤ) / (Int.gcd r (m : ℤ) : ℤ) = (μ : ℤ) := by
      rw [← hg, hμ]; push_cast; exact Int.mul_ediv_cancel_left _ hg0
    rw [e1, e2] at this
    exact this
  -- primes of g in residue classes
  have hpr3 : ¬ 3 ∣ lambdaA (-1) g → ∀ ℓ ∈ g.primeFactors, ℓ ≠ 3 → ℓ % 3 = 1 := by
    intro hnd ℓ hℓ hℓ3
    have hpp := Nat.prime_of_mem_primeFactors hℓ
    have hl1 : ℓ + 1 ∣ lambdaA (-1) g := ((lam_dvd_iff g _).1 dvd_rfl).2 ℓ hℓ
    by_contra hne
    have h0 : ℓ % 3 ≠ 0 := fun h0 =>
      hℓ3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
    apply hnd
    exact (show 3 ∣ ℓ + 1 by omega).trans hl1
  have hpr4 : ¬ 4 ∣ lambdaA (-1) g → ∀ ℓ ∈ g.primeFactors, ℓ % 4 = 1 := by
    intro hnd ℓ hℓ
    have hpp := Nat.prime_of_mem_primeFactors hℓ
    have hl1 : ℓ + 1 ∣ lambdaA (-1) g := ((lam_dvd_iff g _).1 dvd_rfl).2 ℓ hℓ
    have hodd : ℓ % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat hgodd (Nat.dvd_of_mem_primeFactors hℓ))
    by_contra hne
    apply hnd
    exact (show 4 ∣ ℓ + 1 by omega).trans hl1
  refine ⟨ρ, μ, hμpos, hρ, hμ, hρμ, hgodd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h3 h3g
    have : 3 ∣ Nat.gcd g (lambdaA (-1) g) := Nat.dvd_gcd h3g h3
    rw [Nat.Coprime.gcd_eq_one hglam] at this
    omega
  · intro hnd h3g
    exact sqf_mod_one (by norm_num) hGsq (fun ℓ hℓ => hpr3 hnd ℓ hℓ (fun h => h3g (h ▸ Nat.dvd_of_mem_primeFactors hℓ)))
  · intro hnd
    exact sqf_mod_one (by norm_num) hGsq (hpr4 hnd)
  · intro h3 h3m
    have : (3 : ℤ) ∣ ((Nat.gcd (lambdaA (-1) g) m : ℕ) : ℤ) := by
      exact_mod_cast Nat.dvd_gcd h3 h3m
    have h5 := this.trans hC2
    omega
  · intro h4 h4m
    have : (4 : ℤ) ∣ ((Nat.gcd (lambdaA (-1) g) m : ℕ) : ℤ) := by
      exact_mod_cast Nat.dvd_gcd h4 h4m
    have h5 := this.trans hC2
    omega
  · intro h3g h3μ
    have hnl : ¬ 3 ∣ lambdaA (-1) g := fun h => by
      have : 3 ∣ Nat.gcd g (lambdaA (-1) g) := Nat.dvd_gcd h3g h
      rw [Nat.Coprime.gcd_eq_one hglam] at this
      omega
    obtain ⟨g₀, hg₀⟩ := h3g
    have hg0sq : Squarefree g₀ := Squarefree.squarefree_of_dvd (show g₀ ∣ g from ⟨3, by rw [hg₀]; ring⟩) hGsq
    have h3g₀ : ¬ 3 ∣ g₀ := fun h => by
      obtain ⟨c, hc⟩ := h
      have : 3 * 3 ∣ g := ⟨c, by rw [hg₀, hc]; ring⟩
      exact absurd (hGsq 3 this) (by norm_num)
    have hg₀1 : g₀ % 3 = 1 := by
      refine sqf_mod_one (by norm_num) hg0sq (fun ℓ hℓ => ?_)
      have hℓg : ℓ ∈ g.primeFactors := by
        have := Nat.primeFactors_mono (show g₀ ∣ g from ⟨3, by rw [hg₀]; ring⟩) hGsq.ne_zero
        exact this hℓ
      refine hpr3 hnl ℓ hℓg (fun h => h3g₀ (h ▸ Nat.dvd_of_mem_primeFactors hℓ))
    have h9m : 9 ∣ m := by
      obtain ⟨μ', hμ'⟩ := h3μ
      have e : m = 3 * g₀ * μ := by rw [← hg₀]; exact hμ
      exact ⟨g₀ * μ', by rw [e, hμ']; ring⟩
    have h3g' : 3 ∣ g := ⟨g₀, hg₀⟩
    have hC3' := hC3 h3g' h9m
    obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.1 hC3'.symm
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (g₀ : ℤ) = 3 * k + 1 := ⟨(g₀ : ℤ) / 3, by omega⟩
    have hρ' : r = 3 * (3 * k + 1) * ρ := by
      rw [hρ, hg₀]; push_cast; rw [hk]
    have key : (3 : ℤ) * (ρ - 1) = 3 * (3 * (j - k * ρ)) := by
      linear_combination (-1 : ℤ) * hρ' + hj
    have h5 := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) key
    have h6 : (3 : ℤ) ∣ ρ - 1 := ⟨_, h5⟩
    omega
  · intro h3 h0
    have h3z : (3 : ℤ) ∣ ρ := by omega
    have : 3 ∣ Int.gcd ρ μ := Int.dvd_gcd h3z (by exact_mod_cast h3)
    rw [hρμ] at this; omega
  · intro h2
    by_contra hne
    have h2z : (2 : ℤ) ∣ ρ := by omega
    have : 2 ∣ Int.gcd ρ μ := Int.dvd_gcd h2z (by exact_mod_cast h2)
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
