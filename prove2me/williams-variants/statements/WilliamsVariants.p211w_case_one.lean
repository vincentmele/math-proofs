import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P16_CaseI

namespace WilliamsVariants

open ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
theorem p211w_case_one
    (C X : ℝ) (hX2 : 2 ≤ X) (hXleZ : X ≤ X ^ CpConst)
    (hZhalf_gt_X : X < X ^ CpConst / 2)
    (hCp_le_C : CpConst ≤ C)
    (m t B : ℕ) (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (p0 M : ℕ) (hMdef : M = p0 ^ 2 - 1)
    (hp0prime : p0.Prime) (hp0mod : p0 % 24 = 23) (hp0m : p0 % m = t % m)
    (hp0_gt_Z : X ^ CpConst < (p0 : ℝ))
    (hp0log : Real.log (p0 : ℝ) ≤ (C - 1) * X ^ 3 * Real.log X)
    (S F : Finset ℕ)
    (hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X)
    (hFsub : ∀ f ∈ F, f ∈ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst))
    (hSdvdM : ∀ p ∈ S, (p ^ 2 - 1) ∣ M)
    (hp0Smod : ∀ p ∈ S, p0 ≡ p [MOD (p ^ 2 - 1) / 2])
    (hScopM : ∀ p ∈ S, Nat.Coprime p M)
    (hFcopM : ∀ f ∈ F, Nat.Coprime f M)
    (hFdvdM : ∀ f ∈ F, (f ^ 2 - 1) ∣ M)
    (hp0Fmod : ∀ f ∈ F, p0 ≡ f [MOD (f ^ 2 - 1) / 2])
    (hFbig : S.card + ⌊X ^ 6⌋₊ ≤ F.card)
    (hDcover : ∀ g ∈ coverGroup M S,
      ∃ T ⊆ S, ∏ p ∈ T, toUnitM M p = g)
    (hDindex : ((coverGroup M S).index : ℝ) ≤ X ^ (0.6 : ℝ)) :
      ∃ (p₀ : ℕ) (pool : Finset ℕ) (corr : List ℕ) (q : ℕ → ℕ)
        (pairs : ℕ → Finset (Finset ℕ × Finset ℕ)) (D : Subgroup (ZMod (p₀ ^ 2 - 1))ˣ),
        (2 ≤ X) ∧
        (pool.card = ⌊X ^ 6⌋₊) ∧
        ((D.index : ℝ) ≤ X ^ (0.6 : ℝ)) ∧
        (∀ f ∈ pool, Real.log f ≤ C * Real.log X) ∧
        (Real.log p₀ + (corr.map (fun p : ℕ => Real.log p)).sum +
          ∑ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, Real.log r ≤ C * X ^ 3 * Real.log X) ∧
        p₀.Prime ∧
        (p₀ % 24 = 23) ∧
        (∀ f ∈ pool, f.Prime ∧ f % 24 = 11 ∧ (f ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧
          p₀ ≡ f [MOD (f ^ 2 - 1) / 2]) ∧
        (∀ r ∈ ShuniaWilliams.blockPrimes pairs corr.length, r.Prime ∧ r % 24 = 11 ∧
          (r ^ 2 - 1) ∣ (p₀ ^ 2 - 1) ∧ p₀ ≡ r [MOD (r ^ 2 - 1) / 2]) ∧
        (∀ p ∈ corr, p.Prime ∧ p % 24 = 11 ∧ (q p = 1 ∨ (q p).Prime) ∧ q p ∣ p + 1 ∧
          Nat.Coprime (q p) ((p ^ 2 - 1) / q p) ∧ (p ^ 2 - 1) / q p ∣ p₀ ^ 2 - 1 ∧
          p₀ ≡ p [MOD (p ^ 2 - 1) / q p / 2]) ∧
        corr.Nodup ∧
        (p₀ ∉ pool ∧ p₀ ∉ corr ∧ p₀ ∉ ShuniaWilliams.blockPrimes pairs corr.length) ∧
        Disjoint pool corr.toFinset ∧
        Disjoint pool (ShuniaWilliams.blockPrimes pairs corr.length) ∧
        Disjoint corr.toFinset (ShuniaWilliams.blockPrimes pairs corr.length) ∧
        (∀ j < corr.length, ∀ uv ∈ pairs j, Disjoint uv.1 uv.2) ∧
        (∀ j < corr.length, ∀ j' < corr.length, ∀ uv ∈ pairs j, ∀ uv' ∈ pairs j',
          (j, uv) ≠ (j', uv') → Disjoint (uv.1 ∪ uv.2) (uv'.1 ∪ uv'.2)) ∧
        (∀ r ∈ pool ∪ corr.toFinset ∪ ShuniaWilliams.blockPrimes pairs corr.length,
          Nat.Coprime r (p₀ ^ 2 - 1)) ∧
        (∀ p ∈ corr, ∀ r ∈ insert p₀ (pool ∪ corr.toFinset ∪
          ShuniaWilliams.blockPrimes pairs corr.length), Nat.Coprime r (q p)) ∧
        (∀ g ∈ D, ∃ T ⊆ corr.toFinset,
          ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))) ∧
        (∀ j < corr.length, ∀ uv ∈ pairs j,
          (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]) ∧
        (∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
          ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
            ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
              (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a) := by
  sorry

end WilliamsVariants
