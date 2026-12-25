import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P16_CaseI

namespace WilliamsVariants

open ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
theorem p211w_case_two
    (C X : ℝ) (hX2 : 2 ≤ X) (hXleZ : X ≤ X ^ CpConst)
    (hZhalf_gt_X : X < X ^ CpConst / 2)
    (hCp_le_C : CpConst ≤ C)
    (m t B : ℕ) (hm : 1 < m) (hodd : Odd m) (ht : (t ^ 2 + 1) % m = 0)
    (p0 M : ℕ) (hMdef : M = p0 ^ 2 - 1)
    (hp0prime : p0.Prime) (hp0mod : p0 % 24 = 23) (hp0m : p0 % m = t % m)
    (hp0_gt_Z : X ^ CpConst < (p0 : ℝ))
    (hp0log : Real.log (p0 : ℝ) ≤
      (C - CpConst - 1) * X ^ 3 * Real.log X)
    (s R : ℕ) (hR : R = ⌈X ^ 2⌉₊)
    (setup : RowSetup X CpConst s R ℕ) (hMsetup : setup.M = M)
    (F Sset : Finset ℕ) (f : Fin s → ↥Sset)
    (hfinj : Function.Injective (fun j : Fin s => (f j).1))
    (hSpos : 0 < Sset.card)
    (hSsubP1 : ∀ p ∈ Sset, p ∈ smoothFilter m t B 2 aConst X)
    (hSdel : ∀ p ∈ Sset, Nat.Coprime p M ∧ Nat.Coprime (setup.qfun p) M)
    (hq_spec : ∀ p ∈ Sset, setup.qfun p = 1 ∨
      ((setup.qfun p).Prime ∧ 3 < setup.qfun p ∧ setup.qfun p ∣ p + 1 ∧
        ¬ (setup.qfun p) ^ 2 ∣ p + 1))
    (hq_lt_half : ∀ p ∈ Sset, (setup.qfun p : ℝ) < X / 2)
    (hp0Pmod : ∀ p ∈ Sset, p0 ≡ p [MOD (p ^ 2 - 1) / setup.qfun p / 2])
    (hPdvdM : ∀ p ∈ Sset, ((p ^ 2 - 1) / setup.qfun p) ∣ M)
    (hFsub : ∀ q ∈ F, q ∈ smoothFilter m t B KConst (aConst / (2 * CpConst))
      (X ^ CpConst))
    (hblocksSubF : ∀ j i, setup.blocks (j, i) ⊆ F)
    (hFcopM : ∀ q ∈ F, Nat.Coprime q M)
    (hFdvdM : ∀ q ∈ F, (q ^ 2 - 1) ∣ M)
    (hp0Fmod : ∀ q ∈ F, p0 ≡ q [MOD (q ^ 2 - 1) / 2])
    (pairs : ℕ → Finset (Finset ℕ × Finset ℕ))
    (hpairs : pairs = pairsOfDraw setup f)
    (hgood : ∀ g ∈ coverGroup M Sset,
      ∃ T : Finset (Fin s), ∏ i ∈ T, toUnitM M (f i).1 = g)
    (hrowgood : ∀ j : Fin s,
      rowGoodClause setup j (drawPrefixNat f j) (setup.qfun (f j).1))
    (hFbig : (corrOfDraw f).toFinset.card +
      (ShuniaWilliams.blockPrimes pairs (corrOfDraw f).length).card +
      ⌊X ^ 6⌋₊ ≤ F.card)
    (hblockCard_X3 : ((ShuniaWilliams.blockPrimes pairs
      (corrOfDraw f).length).card : ℝ) ≤ X ^ 3)
    (hDindex : ((coverGroup M Sset).index : ℝ) ≤ X ^ (0.6 : ℝ)) :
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
