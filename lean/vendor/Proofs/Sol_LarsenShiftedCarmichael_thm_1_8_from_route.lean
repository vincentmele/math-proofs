/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.thm_1_8_from_route`, Prove2Me theorem b400c9f2-5929-534b-ad84-e05da2b5b168
  https://prove2.me/theorems/b400c9f2-5929-534b-ad84-e05da2b5b168
Submission 044cfc63-f8f4-4d43-877a-ded74dddde50 by vincentmele,
  submitted 2026-12-29 20:45 UTC, accepted 2026-12-29 20:47 UTC.
Statement by vincentmele, published 2026-12-29 18:25 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-29 20:47 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_8_from_route`;
  6 other top-level named declarations made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Definitions.Def_LarsenShiftedCarmichaelV3
import Theorems.Thm_LarsenShiftedCarmichael_larsen_lemma_16_17
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_7_third
import Theorems.Thm_LarsenShiftedCarmichael_lemma_9_9_from_prop1
import Theorems.Thm_LarsenShiftedCarmichael_p246w_class
import Theorems.Thm_LarsenShiftedCarmichael_p246w_witness

namespace P257E2P
open LarsenShiftedCarmichael

private lemma carLam_eq {n : ℕ} (hn : n ≠ 0) : carLam n = ArithmeticFunction.carmichael n :=
  (ArithmeticFunction.carmichael_eq_exponent hn).symm

private lemma carLam_pos {n : ℕ} (hn : n ≠ 0) : 0 < carLam n := by
  have : NeZero n := ⟨hn⟩
  unfold carLam
  exact Monoid.exponent_pos.2 Monoid.ExponentExists.of_finite

private lemma carLam_dvd_totient {n : ℕ} (hn : n ≠ 0) : carLam n ∣ Nat.totient n := by
  rw [carLam_eq hn]; exact ArithmeticFunction.carmichael_dvd_totient n

private lemma g_facts {m : ℕ} (hm : 0 < m) {r : ℤ} (hr : IsCompatible r m) :
    0 < Int.gcd r m ∧ Int.gcd r m ∣ m ∧ ((Int.gcd r m : ℕ) : ℤ) ∣ r ∧ Odd (Int.gcd r m) ∧
      Squarefree (Int.gcd r m) ∧ Nat.Coprime (Int.gcd r m) (Nat.totient (Int.gcd r m)) ∧
      Nat.Coprime (Int.gcd r m) (carLam (Int.gcd r m)) := by
  have h1 := hr.1
  have hgm : Int.gcd r m ∣ m := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right r m)
  have hgpos : 0 < Int.gcd r m := Int.gcd_pos_of_ne_zero_right r (by exact_mod_cast hm.ne')
  set g := Int.gcd r m with hg
  have hcop : Nat.Coprime g (2 * Nat.totient g) := h1
  have hcop2 : Nat.Coprime g (Nat.totient g) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ 2) hcop
  refine ⟨hgpos, hgm, Int.gcd_dvd_left r m, ?_, ?_, hcop2, ?_⟩
  · by_contra hev
    have h2 : 2 ∣ g := by
      rcases Nat.even_or_odd g with he | ho
      · exact even_iff_two_dvd.1 he
      · exact absurd ho hev
    have : 2 ∣ Nat.gcd g (2 * Nat.totient g) := Nat.dvd_gcd h2 (dvd_mul_right 2 _)
    rw [h1] at this; omega
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    obtain ⟨k, hk⟩ := hpp
    have hpg : p ∣ g := ⟨p * k, by rw [hk]; ring⟩
    have hpn : p ∣ p * k := dvd_mul_right p k
    have h3 : Nat.totient (p * (p * k)) = p * Nat.totient (p * k) :=
      Nat.totient_mul_of_prime_of_dvd hp hpn
    have h4 : p ∣ Nat.totient g := by
      have : g = p * (p * k) := by rw [hk]; ring
      rw [this, h3]; exact dvd_mul_right _ _
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpg (Nat.Coprime.coprime_dvd_right h4 hcop2)) (dvd_refl p)
    exact hp.one_lt.ne' this
  · exact Nat.Coprime.coprime_dvd_right (carLam_dvd_totient hgpos.ne') hcop2

private lemma reduce (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) :
    ∃ (m'' : ℕ) (r'' : ℤ), 0 < m'' ∧ m ∣ m'' ∧ r'' ≡ r [ZMOD m] ∧ IsCompatible r'' m'' ∧
      ∃ t : ℤ, PlusMinusOne12 t ∧ Mod12First r'' m'' t ∧ Mod12Second r'' m'' t := by
  obtain ⟨m', r', hm', hmm', hrr', hc', ⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩ := larsen_lemma_16_17 m hm r hr
  rcases lemma_9_7_third m' hm' r' hc' ⟨t1, ht1, h1⟩ ⟨t2, ht2, h2⟩ with h | ⟨p, hp, hmp, hp12, r'', hr''1, hr''0, hc'', hg, hgg, t, ht, ht1', ht2'⟩
  · exact ⟨m', r', hm', hmm', hrr', hc', h⟩
  · refine ⟨p * m', r'', Nat.mul_pos hp.pos hm', dvd_trans hmm' (dvd_mul_left m' p), ?_, hc'', t, ht, ht1', ht2'⟩
    exact (Int.ModEq.of_dvd (by exact_mod_cast hmm') hr''1).trans hrr'

private lemma core (h96 : SquareMultiplierProperty) (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (t : ℤ)
    (ht : PlusMinusOne12 t) (h1 : Mod12First r m t) (h2 : Mod12Second r m t) :
    ∃ M : ℕ, SquareWitness r m M := by
  obtain ⟨q, a, hq, hAq, hBq, hcop, hpm, ha1, ha2⟩ := p246w_class m hm r hr t ht h1 h2
  obtain ⟨hgpos, hgm, hgr, hodd, hsqf, hcop0, hcopL⟩ := g_facts hm hr
  obtain ⟨P, hPsq, hPodd, hP2, hPp, hlam, hlq, hlg, hinv, hsq⟩ :=
    h96 q hq a hcop hpm (Int.gcd r m) hgpos hodd hsqf
  exact ⟨Int.gcd r m * P, p246w_witness m hm r hr q a hq hAq hBq hcop ha1 ha2 P hPsq hPodd hP2 hPp hlam hlq hlg hinv hsq⟩

end P257E2P

open LarsenShiftedCarmichael in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_thm_1_8_from_route (h17 : Prop1HoldsAllL0 (1 / 108)) (h96 : SquareMultiplierProperty)
    (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : IsCompatible r m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ^ ((1 : ℝ) / 108 - ε) < (carmichaelCountAP r m x : ℝ) := by
  obtain ⟨m'', r'', hm'', hmm'', hrr'', hc'', t, ht, h1, h2⟩ := P257E2P.reduce m hm r hr
  obtain ⟨M, hM⟩ := P257E2P.core h96 m'' hm'' r'' hc'' t ht h1 h2
  obtain ⟨x₀, hx₀⟩ := (lemma_9_9_from_prop1 m'' hm'' r'' M).2 h17 hM ε hε
  refine ⟨x₀, fun x hx => (hx₀ x hx).trans_le ?_⟩
  have hle : ({n : ℕ | ABCarmichael.IsABCarmichael 1 1 n ∧ (n : ℤ) ≡ r'' [ZMOD m''] ∧ M ∣ n ∧ (n : ℝ) ≤ x}.ncard)
      ≤ carmichaelCountAP r m x := by
    unfold carmichaelCountAP
    apply Set.ncard_le_ncard _ ((Set.finite_Iic ⌊x⌋₊).subset (fun n hn => Nat.le_floor hn.2.2))
    intro n hn
    obtain ⟨hn1, hn2, -, hn4⟩ := hn
    exact ⟨hn1, (Int.ModEq.of_dvd (by exact_mod_cast hmm'') hn2).trans hrr'', hn4⟩
  exact_mod_cast hle
