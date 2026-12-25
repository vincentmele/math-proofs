import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1

namespace WilliamsVariants

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
theorem p211w_top_j9 :
    ∀ (X : ℝ),
    ∀ (C_pp : ℝ),
    ∀ (C : ℝ),
    ∀ (hdef_C : C = (CpConst + 2 + C_pp * (CpConst + 2) : ℝ)),
    ∀ (G : Prop) (hG : G =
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
          (∀ g : (ZMod (p₀ ^ 2 - 1))ˣ, g ∈ D → ∃ T ⊆ corr.toFinset,
          ∏ p ∈ T, (p : ZMod (p₀ ^ 2 - 1)) = (g : ZMod (p₀ ^ 2 - 1))) ∧
          (∀ j < corr.length, ∀ uv ∈ pairs j,
          (∏ r ∈ uv.1, r) ≡ (∏ r ∈ uv.2, r) [MOD (p₀ ^ 2 - 1) * ((corr.take j).map q).prod]) ∧
          (∀ (j : ℕ) (hj : j < corr.length), ∀ E ⊆ pairs j, (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
          ∀ a : ZMod (q (corr.get ⟨j, hj⟩)), a ≠ 0 → ∃ T ⊆ pairs j \ E,
          ∏ uv ∈ T, ((∏ r ∈ uv.1, (r : ZMod (q (corr.get ⟨j, hj⟩)))) *
          (∏ r ∈ uv.2, (r : ZMod (q (corr.get ⟨j, hj⟩))))⁻¹) = a)),
    ∀ (hCpp_pos : 0 < C_pp),
    ∀ (hCp_pos : 0 < CpConst),
    ∀ (hC_ge_Cp : CpConst ≤ C),
    ∀ (K5 X5 : ℝ),
    ∀ (K5' : ℝ),
    ∀ (hdef_K5' : K5' = (max K5 0 : ℝ)),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    ∀ (hconstVal : ℝ),
    ∀ (hdef_hconstVal : hconstVal = (CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000 : ℝ)),
    ∀ (hX2 : 2 ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
    ∀ (hconst_le : hconstVal ≤ X ^ (aConst / 60)),
    ∀ (hV_gt3 : 3 < X ^ ((1 - aConst) / 2)),
    ∀ (hmarginI : X ^ (1 - alphaIn) + X ^ (0.61 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginDiff : 2 * X ^ (1 - alphaIn) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginII : 6 * X ^ (0.54 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hFmargin : X ^ (0.61 : ℝ) ≤ X ^ 7 / 2),
    ∀ (hX1 : 1 ≤ X),
    ∀ (hXpos : 0 < X),
    ∀ (hlog_nonneg : 0 ≤ Real.log X),
    ∀ (hlog_ge1 : 1 ≤ Real.log X),
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (P' : Finset ℕ),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    ∀ (qfunAll : ℕ → ℕ),
    ∀ (hdef_qfunAll : qfunAll = (fun x => if x ∈ P' then qfun x else 1 : ℕ → ℕ)),
    ∀ (hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p),
    ∀ (hqAll_pos : ∀ (x : ℕ), 0 < qfunAll x),
    ∀ (U : Finset ℕ),
    ∀ (hdef_U : U = (F ∪ P' : Finset ℕ)),
    ∀ (p0 : ℕ),
    ∀ (hp0prime : Nat.Prime p0),
    ∀ (hp0gtZ : X ^ CpConst < (↑p0 : ℝ)),
    ∀ (hp048 : p0 % 48 = 47),
    ∀ (hp0m : p0 % m = t % m),
    ∀ (M : ℕ),
    ∀ (hdef_M : M = (p0 ^ 2 - 1 : ℕ)),
    ∀ (hMpos : 0 < M),
    ∀ (hMgt1 : 1 < M),
    ∀ (dU : ℕ → ℕ),
    ∀ (hdef_dU : dU = (fun u => (u ^ 2 - 1) / qfunAll u : ℕ → ℕ)),
    ∀ (hpdu : ∀ u ∈ U, p0 ≡ u [MOD dU u / 2]),
    ∀ (Lf : ℕ),
    ∀ (hdef_Lf : Lf = (F.lcm fun (f : ℕ) => f ^ 2 - 1 : ℕ)),
    ∀ (Lp : ℕ),
    ∀ (hdef_Lp : Lp = (P'.lcm fun (p : ℕ) => (p ^ 2 - 1) / qfun p : ℕ)),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    ∀ (Pdel : Finset ℕ),
    ∀ (hdef_Pdel : Pdel = ((Finset.filter (fun (p : ℕ) => p.Coprime M ∧ (qfun p).Coprime M) (P')) : Finset ℕ)),
    ∀ (Fdel : Finset ℕ),
    ∀ (hdef_Fdel : Fdel = ((Finset.filter (fun (f : ℕ) => f.Coprime M) (F)) : Finset ℕ)),
    ∀ (hFdel_size : X ^ 7 / 2 ≤ (↑Fdel.card : ℝ)),
    ∀ (hA_dvd_M : A ∣ M),
    ∀ (S : Finset ℕ),
    ∀ (hSsub : S ⊆ Pdel),
    ∀ (hDH : Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) ≤ Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1})),
    ∀ (hrel : (↑((Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ))).relIndex (Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1}))) : ℝ) ≤ X ^ deltaIn),
    ∀ (hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X),
    ∀ (hFsub_bridge : ∀ f ∈ Fdel, f ∈ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hSdel : ∀ p ∈ S, p.Coprime M ∧ (qfunAll p).Coprime M),
    ∀ (hFcopM : ∀ f ∈ Fdel, f.Coprime M),
    ∀ (hFdvdM : ∀ f ∈ Fdel, f ^ 2 - 1 ∣ M),
    ∀ (hp0Fmod : ∀ f ∈ Fdel, p0 ≡ f [MOD (f ^ 2 - 1) / 2]),
    ∀ (hp0PdvdM : ∀ p ∈ S, dU p ∣ M),
    ∀ (s : ℕ),
    ∀ (hdef_s : s = (sCaseII X : ℕ)),
    ∀ (R : ℕ),
    ∀ (hdef_R : R = (RCaseII X : ℕ)),
    ∀ (Lb : ℕ),
    ∀ (hdef_Lb : Lb = (LCaseII X : ℕ)),
    ∀ (hs_high' : (↑s : ℝ) ≤ 2 * X ^ (0.01 : ℝ)),
    ∀ (hsRL_le_X3 : (↑(s * R * Lb) : ℝ) ≤ X ^ 3),
    ∀ (Bfun : Fin s × Fin R → Finset ℕ),
    ∀ (hBsub : ∀ (j : Fin s) (i : Fin R), Bfun (j, i) ⊆ Fdel),
    ∀ (hBcard : ∀ (j : Fin s) (i : Fin R), (Bfun (j, i)).card = Lb),
    ∀ (hR_eq : R = ⌈X ^ 2⌉₊),
    ∀ (hsetup_Prime : ∀ (j : Fin s) (i : Fin R), ∀ r ∈ Bfun (j, i), Nat.Prime r),
    ∀ (hsetup_Range : ∀ (j : Fin s) (i : Fin R), ∀ r ∈ Bfun (j, i), X ^ CpConst / 2 < (↑r : ℝ) ∧ (↑r : ℝ) ≤ X ^ CpConst),
    ∀ (hsetup_Card : ∀ (j : Fin s) (i : Fin R), (↑(Bfun (j, i)).card : ℝ) ≤ (↑⌈X ^ (0.02 : ℝ)⌉₊ : ℝ)),
    ∀ (hsetup_Coll : ∀ (j : Fin s) (h : Fin (↑j : ℕ) → ℕ) (i : Fin R), histMod M qfunAll h < 2 ^ (Bfun (j, i)).card),
    ∀ (hsetup_Coprime : ∀ (j : Fin s) (h : Fin (↑j : ℕ) → ℕ) (i : Fin R), ∀ r ∈ Bfun (j, i), r.Coprime (histMod M qfunAll h)),
    ∀ (hsetup_Disj : ∀ (j : Fin s) (i : Fin R) (j' : Fin s) (i' : Fin R), (j, i) ≠ (j', i') → Disjoint (Bfun (j, i)) (Bfun (j', i'))),
    ∀ (setup : RowSetup X CpConst s R ℕ),
    ∀ (hdef_setup : setup = ({ blocks := Bfun, M := M, qfun := qfunAll, hMpos := hMpos, hqpos := hqAll_pos, hblockPrime := hsetup_Prime, hblockRange := hsetup_Range, hblockCard := hsetup_Card, hblockColl := hsetup_Coll, hblockCoprime := hsetup_Coprime, hblockDisj := hsetup_Disj } : RowSetup X CpConst s R ℕ)),
    ∀ (hSpos : 0 < S.card),
    ∀ (Dexpr : Subgroup (ZMod M)ˣ),
    ∀ (hdef_Dexpr : Dexpr = (Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) : Subgroup (ZMod M)ˣ)),
    ∀ (f : Fin s → ↥S),
    ∀ (hrowgood : ∀ (j : Fin s), rowGoodClause setup j (drawPrefixNat f j) (setup.qfun (↑(f j) : ℕ))),
    ∀ (hfinj : Function.Injective fun j => (↑(f j) : ℕ)),
    ∀ (hgood_bridge : ∀ g ∈ coverGroup M S, ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnitM M (↑(f i) : ℕ) = g),
    G := by
  sorry

end WilliamsVariants
