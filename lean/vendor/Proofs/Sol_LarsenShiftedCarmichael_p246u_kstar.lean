/- Vendored from Prove2Me (https://prove2.me) by tools/generate_lake.py of math-proofs.
Accepted proof of theorem `LarsenShiftedCarmichael.p246u_kstar`, Prove2Me theorem 676debfb-1bf0-55d6-8c2f-b56e3c07fb0c
  https://prove2.me/theorems/676debfb-1bf0-55d6-8c2f-b56e3c07fb0c
Submission 4284346f-c2b8-477a-b343-9224c4902aa4 by vincentmele,
  submitted 2026-12-30 02:37 UTC, accepted 2026-12-30 02:40 UTC.
Statement by vincentmele, published 2026-12-30 02:14 UTC.
Licence: Apache License 2.0, under Prove2Me's terms for contributions from 2026-09-24 15:55 UTC.
  (This proof is dated 2026-12-30 02:40 UTC.)
Mechanical edits: this comment; `theorem solution` renamed
  `_root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_kstar`;
  1 other top-level named declaration made `private`. Otherwise the accepted text, byte for byte.
-/
import Mathlib
import Definitions.Def_ABCarmichael
import Definitions.Def_LarsenShiftedCarmichael
import Theorems.Thm_LarsenShiftedCarmichael_p246u_index
import Theorems.Thm_LarsenShiftedCarmichael_p246u_reduce

/-!
# Fact K*: every cofactor escapes the subgroups of odd index

A proper subgroup `H` of odd index of `(ℤ/L)ˣ` has an odd prime `p` dividing its index; by `p246u_reduce` the residues
in `H` lie, modulo `L(p)`, in a subgroup `G` of index divisible by `p`, so `L(p) > 1` and `p ≥ y^α`. By Lemma 4.4
(`p246u_index`) at most `2|𝒟|/p ≤ 2|𝒟|/y^α` elements `d` have `dk + σ ∈ G`, and `2 log x log log x < c₀ y^α` for
large `y` because `log x ≤ y^γ` with `γ < α`.
-/

namespace P246uKstar

/-- The numerical step: `2 log x · log log x < c₀ y^α`. -/
private lemma numeric (α γ c₀ : ℝ) (hγα : γ < α) (hc₀ : 0 < c₀) :
    ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → ∀ x : ℝ, Real.exp 1 ≤ Real.log x → Real.log x ≤ y ^ γ →
      2 * (Real.log x * Real.log (Real.log x)) < c₀ * y ^ α := by
  set ε := (α - γ) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  set K := 4 * |γ| / (c₀ * ε) + 1 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  refine ⟨K ^ (1 / ε) + 2, by
    have : 0 ≤ K ^ (1 / ε) := Real.rpow_nonneg hKpos.le _
    linarith, fun y hy x hx1 hx2 => ?_⟩
  have hy1 : 1 < y := by have : 0 ≤ K ^ (1 / ε) := Real.rpow_nonneg hKpos.le _; linarith
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlx : 1 < Real.log x := lt_of_lt_of_le he1 hx1
  have hlx0 : 0 < Real.log x := by linarith
  -- `γ > 0`, else `log x ≤ y^γ ≤ 1`
  have hγ : 0 < γ := by
    by_contra h
    push Not at h
    have : y ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1.le h
    linarith
  have hll : Real.log (Real.log x) ≤ γ * Real.log y := by
    have := Real.log_le_log hlx0 hx2
    rwa [Real.log_rpow hy0] at this
  have hll0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlx.le
  have hprod : Real.log x * Real.log (Real.log x) ≤ y ^ γ * (γ * Real.log y) :=
    mul_le_mul hx2 hll hll0 (by positivity)
  -- `log y ≤ y^ε / ε`
  have hlogle : Real.log y ≤ y ^ ε / ε := Real.log_le_rpow_div hy0.le hεpos
  -- `y^ε ≥ K`
  have hyK : K < y ^ ε := by
    have h1 : K ^ (1 / ε) < y := by linarith
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hKpos.le _) h1 hεpos
    rwa [← Real.rpow_mul hKpos.le, one_div, inv_mul_cancel₀ hεpos.ne', Real.rpow_one] at h2
  have hyε : 0 < y ^ ε := Real.rpow_pos_of_pos hy0 ε
  have hα : y ^ α = y ^ γ * (y ^ ε * y ^ ε) := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; congr 1; rw [hε]; ring
  have key : 2 * (γ * Real.log y) < c₀ * (y ^ ε * y ^ ε) := by
    have h1 : 2 * (γ * Real.log y) ≤ 2 * γ * (y ^ ε / ε) := by
      have := mul_le_mul_of_nonneg_left hlogle (by positivity : (0 : ℝ) ≤ 2 * γ)
      linarith
    have h2 : 2 * γ * (y ^ ε / ε) < c₀ * (y ^ ε * y ^ ε) := by
      have hK' : 4 * γ / (c₀ * ε) < y ^ ε := by
        have : 4 * γ / (c₀ * ε) ≤ 4 * |γ| / (c₀ * ε) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have := le_abs_self γ; linarith
        linarith
      rw [div_lt_iff₀ (by positivity)] at hK'
      have : 2 * γ * (y ^ ε / ε) = (2 * γ / ε) * y ^ ε := by ring
      rw [this]
      have h3 : 2 * γ / ε < c₀ * y ^ ε / 2 := by
        rw [div_lt_iff₀ hεpos]
        nlinarith
      nlinarith
    linarith
  calc 2 * (Real.log x * Real.log (Real.log x)) ≤ 2 * (y ^ γ * (γ * Real.log y)) := by linarith
    _ = y ^ γ * (2 * (γ * Real.log y)) := by ring
    _ < y ^ γ * (c₀ * (y ^ ε * y ^ ε)) := mul_lt_mul_of_pos_left key (by positivity)
    _ = c₀ * y ^ α := by rw [hα]; ring

end P246uKstar

open P246uKstar in
open Classical in
theorem _root_.P2MRelease.sol_LarsenShiftedCarmichael_p246u_kstar (α γ c₀ : ℝ) (hγα : γ < α) (hc₀ : 0 < c₀) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ x : ℝ, Real.exp 1 ≤ Real.log x → Real.log x ≤ y ^ γ →
    ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ Q, q ≡ 1 [MOD p] → y ^ α ≤ (p : ℝ)) →
    ∀ D : Finset ℕ, D.Nonempty → (∀ d ∈ D, Nat.Coprime d (∏ q ∈ Q, q)) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → 1 < ∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q →
        ∀ c : ℕ, Nat.Coprime c (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) →
          ((D.filter fun d => d ≡ c [MOD ∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q]).card : ℝ) ≤
            2 * D.card / Nat.totient (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) →
    ∀ k : ℕ, Nat.Coprime k (∏ q ∈ Q, q) → ∀ σ : ℤ, ∀ H : Subgroup (ZMod (∏ q ∈ Q, q))ˣ, H ≠ ⊤ →
      Odd H.index →
      ((D.filter fun d => ∃ u ∈ H, (u : ZMod (∏ q ∈ Q, q)) =
          ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod (∏ q ∈ Q, q))).card : ℝ) <
        c₀ * D.card / (Real.log x * Real.log (Real.log x)) := by
  obtain ⟨y₀, hy₀1, hnum⟩ := numeric α γ c₀ hγα hc₀
  refine ⟨y₀, fun y hy x hx1 hx2 Q hQ hQp D hDne hD hequi k hk σ H hHtop hHodd => ?_⟩
  have hnum' := hnum y hy x hx1 hx2
  have hy0 : 0 < y := by linarith
  -- an odd prime `p` divides the index of `H`
  have hind1 : H.index ≠ 1 := fun h => hHtop (Subgroup.index_eq_one.1 h)
  set p := H.index.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hind1
  have hpdvd : p ∣ H.index := Nat.minFac_dvd _
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpdvd
    exact (Nat.not_even_iff_odd.2 hHodd) (even_iff_two_dvd.2 hpdvd)
  obtain ⟨G, hGdvd, htrans⟩ := LarsenShiftedCarmichael.p246u_reduce Q hQ p hp H hpdvd
  -- `L(p) > 1`
  have hLppos : 0 < (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) := Finset.prod_pos fun q hq => (hQ q (Finset.mem_filter.1 hq).1).pos
  have hLp1 : (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) ≠ 1 := by
    intro h1
    have hdc : G.index ∣ Nat.card (ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))ˣ := Subgroup.index_dvd_card G
    have hc1 : Nat.card (ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))ˣ = 1 := by
      haveI : NeZero (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) := ⟨hLppos.ne'⟩
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, h1, Nat.totient_one]
    rw [hc1] at hdc
    have := Nat.dvd_one.1 (hGdvd.trans hdc)
    exact hp.one_lt.ne' this
  have hLpgt : 1 < (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) := by omega
  -- a prime `q ≡ 1 (p)`, so `p ≥ y^α`
  have hne : (Q.filter (fun q => q ≡ 1 [MOD p])).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hLp1
    rw [h, Finset.prod_empty]
  obtain ⟨q, hq⟩ := hne
  have hpy : y ^ α ≤ (p : ℝ) := hQp p hp hp2 q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2
  -- Lemma 4.4 modulo `L(p)`
  have hGindex : p ≤ G.index := by
    haveI : NeZero (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) := ⟨hLppos.ne'⟩
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)) hGdvd
  have hkLp : Nat.Coprime k (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) :=
    Nat.Coprime.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) hk
  have hDLp : ∀ d ∈ D, Nat.Coprime d (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) := fun d hd =>
    Nat.Coprime.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) (hD d hd)
  have hequi' : ∀ c : ℕ, Nat.Coprime c (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) →
      ((D.filter fun d => d ≡ c [MOD (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)]).card : ℝ) ≤ (1 + 1) * D.card / Nat.totient (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) := by
    intro c hc
    have := hequi p hp hp2 hLpgt c hc
    norm_num
    exact this
  have hidx := LarsenShiftedCarmichael.p246u_index (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q) hLppos D 1 hDLp hequi' k hkLp σ G p hp.pos hGindex
  -- membership passes from `H` to `G`
  have hsub : (D.filter fun d => ∃ u ∈ H, (u : ZMod (∏ q ∈ Q, q)) =
        ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod (∏ q ∈ Q, q))) ⊆
      (D.filter fun d => ∃ u ∈ G, (u : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) = ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))) := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, htrans _ hd.2⟩
  have hcard := (Finset.card_le_card hsub)
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hDne.card_pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hyα : 0 < y ^ α := Real.rpow_pos_of_pos hy0 α
  have hlxpos : 0 < Real.log x * Real.log (Real.log x) := by
    have he1 : 1 < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have hlx : 1 < Real.log x := lt_of_lt_of_le he1 hx1
    exact mul_pos (by linarith) (Real.log_pos hlx)
  calc ((D.filter fun d => ∃ u ∈ H, (u : ZMod (∏ q ∈ Q, q)) =
        ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod (∏ q ∈ Q, q))).card : ℝ)
      ≤ ((D.filter fun d => ∃ u ∈ G, (u : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q)) = ((((d * k : ℕ) : ℤ) + σ : ℤ) : ZMod (∏ q ∈ Q.filter (fun q => q ≡ 1 [MOD p]), q))).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ (1 + 1) * D.card / p := hidx
    _ ≤ 2 * D.card / y ^ α := by
        rw [show (1 + 1 : ℝ) = 2 by norm_num]
        exact div_le_div_of_nonneg_left (by positivity) hyα hpy
    _ < c₀ * D.card / (Real.log x * Real.log (Real.log x)) := by
        rw [div_lt_div_iff₀ hyα hlxpos]
        have := mul_lt_mul_of_pos_left hnum' hDpos
        nlinarith
