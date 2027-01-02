import Mathlib
import Definitions.Def_PomeranceWagstaff
import Definitions.Def_PomeranceWagstaffBases
import PWExist3
import PWRes1

/-!
# Stage 5c (2): Lemma 7.7 of the paper with the number `k` of units visible

`PW2a.lemma77` (stage 3) gives `PW.RStarChi`, which hides `k`.  The statement of the Prove2Me mission fixes `k = 2` if `α ≡ 1 (mod 4)` and
`k = 3` otherwise, so the proof is repeated here (text of `PWExist3Parts/P2c_l77.lean`, the three `finish` lemmas changed) with
the conclusion `L77Concl`: `k ∈ {2, 3}` units.
-/

namespace PW2a

/-- The conclusion of Lemma 7.7 with `k ∈ {2, 3}` made explicit. -/
def L77Concl (a q : ℕ) (hq : 4 * a ∣ q) (hq0 : 0 < q) (α : ℤ) : Prop :=
  ∃ k : ℕ, (k = 2 ∨ k = 3) ∧ ∃ u : Fin k → ℤ,
    (∀ i, Adm q (u i) ∧ chiA a q hq hq0 ((u i : ℤ) : ZMod q) = 1) ∧ ∏ i, u i ≡ α [ZMOD q]

theorem lemma77_k (h94 : Res94) {a q : ℕ} (hq : 4 * a ∣ q) (hq0 : 0 < q) (hA : AStruct a) {α : ℤ}
    (hα : Int.gcd α q = 1) (hχ : chiA a q hq hq0 (α : ZMod q) = 1)
    (hR1 : 3 ∣ q → (α ≡ 1 [ZMOD 3] ↔ α ≡ 1 [ZMOD 4])) :
    L77Concl a q hq hq0 α := by
  have h4q : 4 ∣ q := (show 4 ∣ 4 * a from ⟨a, rfl⟩).trans hq
  obtain ⟨k, hk, as, has, hprod⟩ := h94 q hq0 α hα (lemma77_rep h4q hq0 hα hR1)
  have hadm : ∀ i, Adm q (as i) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := has i
    refine ⟨?_, h2, ?_⟩
    · rwa [lcm_four h4q] at h1
    · intro ℓ hℓ hℓ2 hℓq hcon
      apply h3 ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓq, hq0.ne'⟩) hℓ2
      have := (Int.modEq_iff_dvd).mp hcon.symm
      simpa using this
  have hunit : ∀ i, IsUnit ((as i : ℤ) : ZMod q) := by
    intro i
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (hadm i).1
    have : (u : ZMod q) * ((as i : ℤ) : ZMod q) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod q)) huv
      simpa using this
    exact IsUnit.of_mul_eq_one (u : ZMod q) (by rw [mul_comm]; exact this)
  have hsign : ∀ i, chiA a q hq hq0 ((as i : ℤ) : ZMod q) = 1 ∨
      chiA a q hq hq0 ((as i : ℤ) : ZMod q) = -1 := fun i => chiA_eq_one_or_neg hq hq0 (hunit i)
  have hprodχ : ∏ i, chiA a q hq hq0 ((as i : ℤ) : ZMod q) = 1 := by
    rw [← map_prod]
    have : ((∏ i, as i : ℤ) : ZMod q) = (α : ZMod q) := by
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hprod
    rw [← hχ]
    congr 1
    rw [← this]; push_cast; rfl
  have finish : ∀ (u : Fin k → ℤ), (∀ i, Adm q (u i)) →
      (∀ i, chiA a q hq hq0 ((u i : ℤ) : ZMod q) = 1) → ∏ i, u i ≡ α [ZMOD q] →
      L77Concl a q hq hq0 α := by
    intro u hu hχu hp
    exact ⟨k, hk, u, fun i => ⟨hu i, hχu i⟩, hp⟩
  have finish2 : ∀ x y : ℤ, Adm q x → Adm q y → chiA a q hq hq0 (x : ZMod q) = 1 →
      chiA a q hq hq0 (y : ZMod q) = 1 → x * y ≡ α [ZMOD q] → L77Concl a q hq hq0 α := by
    intro x y hx hy hχx hχy hp
    refine ⟨2, Or.inl rfl, ![x, y], fun i => ?_, by simpa [Fin.prod_univ_two] using hp⟩
    fin_cases i
    · exact ⟨hx, hχx⟩
    · exact ⟨hy, hχy⟩
  have finish3 : ∀ x y z : ℤ, Adm q x → Adm q y → Adm q z → chiA a q hq hq0 (x : ZMod q) = 1 →
      chiA a q hq hq0 (y : ZMod q) = 1 → chiA a q hq hq0 (z : ZMod q) = 1 → x * y * z ≡ α [ZMOD q] →
      L77Concl a q hq hq0 α := by
    intro x y z hx hy hz hχx hχy hχz hp
    refine ⟨3, Or.inr rfl, ![x, y, z], fun i => ?_, by simpa [Fin.prod_univ_three] using hp⟩
    fin_cases i
    · exact ⟨hx, hχx⟩
    · exact ⟨hy, hχy⟩
    · exact ⟨hz, hχz⟩
  rcases hA with ⟨c, hc⟩ | ⟨c, hc⟩ | hp
  · exact finish as hadm (fun i => chi_one_of_sq hq hq0 hc (hadm i).1) hprod
  · exact finish as hadm (fun i => chi_one_of_three hq hq0 hc (hadm i)) hprod
  · -- a free prime: flip the negative signs in pairs
    rcases hk with rfl | rfl
    · rw [Fin.prod_univ_two] at hprodχ hprod
      have h0 := hsign 0
      have h1 := hsign 1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact finish2 _ _ (hadm 0) (hadm 1) h0 h1 hprod
      · rw [h0, h1] at hprodχ; norm_num at hprodχ
      · rw [h0, h1] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 1) h0 h1
        exact finish2 x' y' hx' hy' hχx' hχy' (hxy.trans hprod)
    · rw [Fin.prod_univ_three] at hprodχ hprod
      have h0 := hsign 0
      have h1 := hsign 1
      have h2 := hsign 2
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact finish3 _ _ _ (hadm 0) (hadm 1) (hadm 2) h0 h1 h2 hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 1) (hadm 2) h1 h2
        refine finish3 (as 0) x' y' (hadm 0) hx' hy' h0 hχx' hχy' ?_
        calc as 0 * x' * y' = as 0 * (x' * y') := by ring
          _ ≡ as 0 * (as 1 * as 2) [ZMOD q] := hxy.mul_left _
          _ = as 0 * as 1 * as 2 := by ring
          _ ≡ α [ZMOD q] := hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 2) h0 h2
        refine finish3 x' (as 1) y' hx' (hadm 1) hy' hχx' h1 hχy' ?_
        calc x' * as 1 * y' = as 1 * (x' * y') := by ring
          _ ≡ as 1 * (as 0 * as 2) [ZMOD q] := hxy.mul_left _
          _ = as 0 * as 1 * as 2 := by ring
          _ ≡ α [ZMOD q] := hprod
      · obtain ⟨x', y', hx', hy', hχx', hχy', hxy⟩ := flip_pair hq hq0 hp (hadm 0) (hadm 1) h0 h1
        refine finish3 x' y' (as 2) hx' hy' (hadm 2) hχx' hχy' h2 ?_
        calc x' * y' * as 2 ≡ as 0 * as 1 * as 2 [ZMOD q] := hxy.mul_right _
          _ ≡ α [ZMOD q] := hprod
      · rw [h0, h1, h2] at hprodχ; norm_num at hprodχ


end PW2a
