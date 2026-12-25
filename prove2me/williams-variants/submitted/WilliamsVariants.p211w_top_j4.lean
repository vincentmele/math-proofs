-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_top_j5

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_j4 :
    ∀ (X : ℝ),
    ∀ (C_pp : ℝ),
    let C : ℝ := CpConst + 2 + C_pp * (CpConst + 2);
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
    ∀ (X0_prop : ℝ),
    ∀ (hprop41 : ∀ (X : ℝ), X0_prop ≤ X → ∀ (A M : ℕ), 0 < A → 1 < M → ∀ (hAM : A ∣ M), √X * Real.log ((↑M : ℝ) * X) ≤ X ^ (1 - etaIn) / (↑A : ℝ) → ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p.Coprime M ∧ p % A = A - 1) → X ^ (1 - alphaIn) / (↑A : ℝ) ≤ (↑P.card : ℝ) → ∃ S ⊆ P, (↑P.card : ℝ) / 2 ≤ (↑S.card : ℝ) ∧ have toUnit := fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1; have H := Subgroup.comap (ZMod.unitsMap hAM) (Subgroup.closure {-1}); let D := Subgroup.closure (toUnit '' (↑S : Set ℕ)); D ≤ H ∧ (↑(D.relIndex H) : ℝ) ≤ X ^ deltaIn ∧ (∀ (ψ : ↥D →* ℂˣ), ψ ≠ 1 → (↑S.card : ℝ) * X ^ (-deltaIn) ≤ ∑ p : ↥S, |(↑((ψ : ↥D → ℂˣ) ⟨toUnit (↑p : ℕ), Subgroup.subset_closure (Exists.intro (↑p : ℕ) ⟨p.property, rfl⟩)⟩) : ℂ).arg| / (2 * Real.pi)) ∧ (∀ (g : ↥D), ∃ T ⊆ S, ∏ p ∈ T, toUnit p = (↑g : (ZMod M)ˣ)) ∧ ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → have Covers := fun (f : Fin s → ↥S) => ∀ (g : ↥D), ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnit (↑(f i) : ℕ) = (↑g : (ZMod M)ˣ); (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter Covers Finset.univ).card : ℝ)),
    ∀ (K5 X5 : ℝ),
    ∀ (hK5bound : ∀ (X : ℝ), X5 ≤ X → ∀ (Q : ℝ), X ^ (0.49 : ℝ) ≤ Q → Q ≤ X → ∀ (s R : ℕ), R = ⌈X ^ 2⌉₊ → ∀ (α : Type) (setup : RowSetup X CpConst s R α) (j : Fin s) (h : Fin (↑j : ℕ) → α), (↑(Finset.filter (fun (q : ℕ) => Nat.Prime q ∧ Q < (↑q : ℝ) ∧ ¬((∀ (ξ : MulChar (ZMod q) ℂ), ξ ≠ 1 → X < ∑ i, ‖1 - (ξ : ZMod q → ℂ) ((↑(rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) * (↑(rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹)‖ ^ 2) ∧ ∀ (E : Finset (Fin R)), (↑E.card : ℝ) ≤ X ^ (0.6 : ℝ) → ∀ (a : ZMod q), a ≠ 0 → ∃ S ⊆ Finset.univ \ E, ∏ i ∈ S, (↑(rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) * (↑(rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹ = a)) (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊)).card : ℝ) ≤ K5 * Q * X ^ (-(0.04 : ℝ))),
    let K5' : ℝ := max K5 0;
    ∀ (hK5'_nonneg : 0 ≤ K5'),
    ∀ (hK5_le_K5' : K5 ≤ K5'),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    let hconstVal : ℝ := CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000;
    ∀ (hX2 : 2 ≤ X),
    ∀ (hXprop : X0_prop ≤ X),
    ∀ (hX5 : X5 ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hP1sub : P1 ⊆ smoothFilter m t B 2 aConst X),
    ∀ (hP2sub : P2 ⊆ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hFcard : X ^ 7 ≤ (↑F.card : ℝ)),
    ∀ (hFlog : Real.log (↑(F.lcm (fun (f : ℕ) => f ^ 2 - 1) : ℕ) : ℝ) ≤ X ^ aConst),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
    ∀ (h12log2_small : 12 * Real.log X ^ 2 ≤ X ^ (aConst / 60)),
    ∀ (hconst_le : hconstVal ≤ X ^ (aConst / 60)),
    ∀ (hV_gt3 : 3 < X ^ ((1 - aConst) / 2)),
    ∀ (hmarginI : X ^ (1 - alphaIn) + X ^ (0.61 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginDiff : 2 * X ^ (1 - alphaIn) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginII : 6 * X ^ (0.54 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hFmargin : X ^ (0.61 : ℝ) ≤ X ^ 7 / 2),
    ∀ (hs_low : X ^ (0.01 : ℝ) ≤ (↑(sCaseII X) : ℝ)),
    ∀ (hs_high : (↑(sCaseII X) : ℝ) ≤ 2 * X ^ (0.01 : ℝ)),
    ∀ (hl_low : X ^ (0.02 : ℝ) ≤ (↑(LCaseII X) : ℝ)),
    ∀ (hl_high : (↑(LCaseII X) : ℝ) ≤ 2 * X ^ (0.02 : ℝ)),
    ∀ (hR_high : (↑(RCaseII X) : ℝ) ≤ 2 * X ^ 2),
    ∀ (hX1 : 1 ≤ X),
    ∀ (hXpos : 0 < X),
    ∀ (hlog_nonneg : 0 ≤ Real.log X),
    ∀ (hlog_ge1 : 1 ≤ Real.log X),
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (hlogX_Z : Real.log (X ^ CpConst) = CpConst * Real.log X),
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (P' : Finset ℕ),
    ∀ (hP'subP1 : P' ⊆ P1),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'card : X ^ (1 - gammaIn) / (↑A : ℝ) ≤ (↑P'.card : ℝ)),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (hYgt : X ^ aConst < Y),
    ∀ (hX049_le_Q : X ^ (0.49 : ℝ) ≤ Q),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    ∀ (hprodeq : (↑A : ℝ) * Q * Y * X ^ aConst ≤ 2 * (X + 1)),
    ∀ (hfiber : ∀ (q : ℕ), (↑(Finset.filter (fun (p : ℕ) => qfun p = q) (P')).card : ℝ) ≤ 2 * X / ((↑A : ℝ) * Q)),
    ∀ (hP'_base : ∀ p ∈ P', Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ ∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst),
    ∀ (hP'ne : P'.Nonempty),
    ∀ (hF_notP' : ∀ f ∈ F, f ∉ P'),
    let qfunAll : ℕ → ℕ := fun x => if x ∈ P' then qfun x else 1;
    ∀ (hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p),
    ∀ (hqAll_not : ∀ x ∉ P', qfunAll x = 1),
    ∀ (hqAll_pos : ∀ (x : ℕ), 0 < qfunAll x),
    let N : ℕ := ⌊X⌋₊ + 1;
    ∀ (hNpos : 0 < N),
    ∀ (hqAll_le_N : ∀ (x : ℕ), qfunAll x ≤ N),
    let U : Finset ℕ := F ∪ P';
    ∀ (p0 : ℕ),
    ∀ (hp0prime : Nat.Prime p0),
    ∀ (hp0gtZ : X ^ CpConst < (↑p0 : ℝ)),
    ∀ (hp048 : p0 % 48 = 47),
    ∀ (hp0m : p0 % m = t % m),
    let M : ℕ := p0 ^ 2 - 1;
    ∀ (hMpos : 0 < M),
    ∀ (hMgt1 : 1 < M),
    let dU : ℕ → ℕ := fun u => (u ^ 2 - 1) / qfunAll u;
    let L : ℕ := U.lcm dU;
    ∀ (hpdu : ∀ u ∈ U, p0 ≡ u [MOD dU u / 2]),
    ∀ (hdusq : ∀ u ∈ U, dU u ∣ p0 ^ 2 - 1),
    ∀ (hp0logL : Real.log (↑p0 : ℝ) ≤ C_pp * Real.log ((↑(2 * m * L) : ℝ) * X ^ CpConst)),
    let Lf : ℕ := F.lcm fun (f : ℕ) => f ^ 2 - 1;
    let Lp : ℕ := P'.lcm fun (p : ℕ) => (p ^ 2 - 1) / qfun p;
    ∀ (hLf_pos : 0 < Lf),
    ∀ (hLp_pos : 0 < Lp),
    ∀ (hL_dvd_prod : L ∣ Lf * Lp),
    ∀ (hL_pos : 0 < L),
    ∀ (hconst_ge1000 : 1000 ≤ X ^ (aConst / 60)),
    ∀ (h2_small3 : 2 ≤ X ^ (aConst / 60)),
    ∀ (hYpos : 0 < Y),
    let V : ℝ := X ^ ((1 - aConst) / 2);
    ∀ (hVpos : 0 < V),
    ∀ (hVhalf : V / 2 < Q),
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hPlog_le : Real.log (↑(P'.lcm (fun (p : ℕ) => (p ^ 2 - 1) / qfun p) : ℕ) : ℝ) ≤ 10 * X ^ aConst * Real.log X ^ 2 + Real.log X + 2 * Y * Real.log X),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogarg_eq : Real.log ((↑(2 * m * L) : ℝ) * X ^ CpConst) = Real.log (2 * (↑m : ℝ)) + Real.log (↑L : ℝ) + Real.log (X ^ CpConst)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hCp_le_hconst : CpConst ≤ hconstVal),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hlog2m_le_Y : Real.log (2 * (↑m : ℝ)) ≤ Y),
    G := by
  intro X C_pp C G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hlogX_Z hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hYgt hX049_le_Q h2Q_lt hqrange hprodeq hfiber hP'_base hP'ne hF_notP' qfunAll hqAll_mem hqAll_not hqAll_pos N hNpos hqAll_le_N U p0 hp0prime hp0gtZ hp048 hp0m M hMpos hMgt1 dU L hpdu hdusq hp0logL Lf Lp hLf_pos hLp_pos hL_dvd_prod hL_pos hconst_ge1000 h2_small3 hYpos V hVpos hVhalf hQpos hA_le_X052 hPlog_le hconst_le_0001 hPlog_bound_X hlogLf_le_X hlogarg_eq hlog2m_nonneg hCp_le_hconst hp0log_bridge hlogM_le_0004 hlog2m_le_Y
  subst hG
  have hlogZ_le_Y : Real.log (X ^ CpConst) ≤ Y := by
    have hcx : CpConst ≤ X ^ (aConst / 60) := le_trans hCp_le_hconst hconst_le
    have hprod : CpConst * Real.log X ≤ X ^ (aConst / 60) * X ^ (aConst / 60) :=
      mul_le_mul hcx hlog_small hlog_nonneg (Real.rpow_pos_of_pos hXpos _).le
    have hpow : X ^ (aConst / 60) * X ^ (aConst / 60) = X ^ (2 * aConst / 60 : ℝ) := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have hexp : 2 * aConst / 60 ≤ aConst := by unfold aConst; norm_num
    have hle : X ^ (2 * aConst / 60 : ℝ) ≤ X ^ aConst := Real.rpow_le_rpow_of_exponent_le hX1 hexp
    calc Real.log (X ^ CpConst) = CpConst * Real.log X := hlogX_Z
      _ ≤ X ^ (aConst / 60) * X ^ (aConst / 60) := hprod
      _ = X ^ (2 * aConst / 60 : ℝ) := hpow
      _ ≤ X ^ aConst := hle
      _ ≤ Y := le_of_lt hYgt
  have hlogX_le_Y : Real.log X ≤ Y := by
    have hexp : aConst / 60 ≤ aConst := by unfold aConst; norm_num
    have hle : X ^ (aConst / 60) ≤ X ^ aConst := Real.rpow_le_rpow_of_exponent_le hX1 hexp
    exact le_trans hlog_small (le_trans hle (le_of_lt hYgt))
  have hlogsq1 : (1 : ℝ) ≤ (Real.log X) ^ 2 := by
    nlinarith only [hlog_ge1]
  have hlogLf_le_Ylog2 : Real.log (Lf : ℝ) ≤ Y * (Real.log X) ^ 2 := by
    have h1 : Real.log (Lf : ℝ) ≤ X ^ aConst := by simpa [Lf] using hFlog
    have h2 : X ^ aConst ≤ Y := le_of_lt hYgt
    have h3 : Y ≤ Y * (Real.log X) ^ 2 := by
      calc Y = Y * 1 := by ring
        _ ≤ Y * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left hlogsq1 hYpos.le
    linarith only [h1, h2, h3]
  have hlogLp_le_Ylog2 : Real.log (Lp : ℝ) ≤ 13 * Y * (Real.log X) ^ 2 := by
    have hYsq : Y ≤ Y * (Real.log X) ^ 2 := by
      calc Y = Y * 1 := by ring
        _ ≤ Y * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left hlogsq1 hYpos.le
    have ht1 : 10 * X ^ aConst * (Real.log X) ^ 2 ≤ 10 * Y * (Real.log X) ^ 2 := by
      have hXa_le_Y : X ^ aConst ≤ Y := le_of_lt hYgt
      have hlog2nn : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
      have hstep := mul_le_mul_of_nonneg_right hXa_le_Y hlog2nn
      calc 10 * X ^ aConst * (Real.log X) ^ 2 =
            10 * (X ^ aConst * (Real.log X) ^ 2) := by ring
        _ ≤ 10 * (Y * (Real.log X) ^ 2) := mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = 10 * Y * (Real.log X) ^ 2 := by ring
    have ht2 : Real.log X ≤ Y * (Real.log X) ^ 2 :=
      le_trans hlogX_le_Y hYsq
    have ht3 : 2 * Y * Real.log X ≤ 2 * Y * (Real.log X) ^ 2 := by
      have hlog_le_sq : Real.log X ≤ (Real.log X) ^ 2 := by
        calc Real.log X = Real.log X * 1 := by ring
          _ ≤ Real.log X * Real.log X :=
              mul_le_mul_of_nonneg_left hlog_ge1 hlog_nonneg
          _ = (Real.log X) ^ 2 := by ring
      have h2Ynn : 0 ≤ 2 * Y := by positivity
      calc 2 * Y * Real.log X = (2 * Y) * Real.log X := by ring
        _ ≤ (2 * Y) * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_le_sq h2Ynn
        _ = 2 * Y * (Real.log X) ^ 2 := by ring
    calc Real.log (Lp : ℝ)
        ≤ 10 * X ^ aConst * (Real.log X) ^ 2 + Real.log X + 2 * Y * Real.log X := hPlog_le
      _ ≤ 10 * Y * (Real.log X) ^ 2 + Y * (Real.log X) ^ 2 +
            2 * Y * (Real.log X) ^ 2 := by
          linarith only [ht1, ht2, ht3]
      _ = 13 * Y * (Real.log X) ^ 2 := by ring
  have hlogL_le_Ylog2 : Real.log (L : ℝ) ≤ 14 * Y * (Real.log X) ^ 2 := by
    have hprod_log : Real.log (L : ℝ) ≤ Real.log (Lf : ℝ) + Real.log (Lp : ℝ) := by
      have hle : L ≤ Lf * Lp := Nat.le_of_dvd (mul_pos hLf_pos hLp_pos) hL_dvd_prod
      calc Real.log (L : ℝ) ≤ Real.log ((Lf * Lp : ℕ) : ℝ) := by
            apply Real.log_le_log (by exact_mod_cast hL_pos)
            exact_mod_cast hle
        _ = Real.log (Lf : ℝ) + Real.log (Lp : ℝ) := by
            rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hLf_pos.ne')
              (by exact_mod_cast hLp_pos.ne')]
    have hYsq : Y ≤ Y * (Real.log X) ^ 2 := by
      calc Y = Y * 1 := by ring
        _ ≤ Y * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left hlogsq1 hYpos.le
    linarith only [hprod_log, hlogLf_le_Ylog2, hlogLp_le_Ylog2, hYsq]
  have hlogarg_le_Ylog2 : Real.log (((2 * m * L : ℕ) : ℝ) * X ^ CpConst) ≤
      16 * Y * (Real.log X) ^ 2 := by
    have hlog2m_le_Ylog2 : Real.log (2 * (m : ℝ)) ≤ Y * (Real.log X) ^ 2 := by
      have h := hlog2m_le_Y
      calc Real.log (2 * (m : ℝ)) ≤ Y := h
        _ = Y * 1 := by ring
        _ ≤ Y * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left hlogsq1 hYpos.le
    have hlogZ_le_Ylog2 : Real.log (X ^ CpConst) ≤ Y * (Real.log X) ^ 2 := by
      have h := hlogZ_le_Y
      calc Real.log (X ^ CpConst) ≤ Y := h
        _ = Y * 1 := by ring
        _ ≤ Y * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left hlogsq1 hYpos.le
    calc Real.log (((2 * m * L : ℕ) : ℝ) * X ^ CpConst)
        = Real.log (2 * (m : ℝ)) + Real.log (L : ℝ) + Real.log (X ^ CpConst) := hlogarg_eq
      _ ≤ Y * (Real.log X) ^ 2 + 14 * Y * (Real.log X) ^ 2 +
            Y * (Real.log X) ^ 2 := by
          linarith [hlog2m_le_Ylog2, hlogL_le_Ylog2, hlogZ_le_Ylog2]
      _ = 16 * Y * (Real.log X) ^ 2 := by ring
  have hp0log_Y : Real.log (p0 : ℝ) ≤ C_pp * (16 * Y * (Real.log X) ^ 2) :=
    le_trans hp0logL (mul_le_mul_of_nonneg_left hlogarg_le_Ylog2 hCpp_pos.le)
  have hlogM_le_Ylog2 : Real.log (M : ℝ) ≤ (32 * C_pp) * Y * (Real.log X) ^ 2 := by
    have hMlog_le : Real.log (M : ℝ) ≤ 2 * Real.log (p0 : ℝ) := by
      have hMcast : (M : ℝ) = ((p0 ^ 2 - 1 : ℕ) : ℝ) := rfl
      have hposM : 0 < ((p0 ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hMpos
      have hle : ((p0 ^ 2 - 1 : ℕ) : ℝ) ≤ ((p0 ^ 2 : ℕ) : ℝ) := by
        have : p0 ^ 2 - 1 ≤ p0 ^ 2 := Nat.sub_le _ _
        exact_mod_cast this
      rw [hMcast]
      calc Real.log ((p0 ^ 2 - 1 : ℕ) : ℝ) ≤ Real.log ((p0 ^ 2 : ℕ) : ℝ) :=
            Real.log_le_log hposM hle
        _ = Real.log ((p0 : ℝ) ^ 2) := by rw [Nat.cast_pow]
        _ = 2 * Real.log (p0 : ℝ) := by rw [Real.log_pow]; norm_num
    calc Real.log (M : ℝ) ≤ 2 * Real.log (p0 : ℝ) := hMlog_le
      _ ≤ 2 * (C_pp * (16 * Y * (Real.log X) ^ 2)) :=
          mul_le_mul_of_nonneg_left hp0log_Y (by norm_num)
      _ = (32 * C_pp) * Y * (Real.log X) ^ 2 := by ring
  -- A * Y ≤ 8 * V
  have hXa_pos : 0 < X ^ aConst := Real.rpow_pos_of_pos hXpos _
  have hAY_prod : (A : ℝ) * Y * (V * X ^ aConst) ≤ 8 * X := by
    have hA_nonneg : 0 ≤ (A : ℝ) := by exact_mod_cast hApos.le
    have h1 : (A : ℝ) * (V / 2) * Y * X ^ aConst ≤
        (A : ℝ) * Q * Y * X ^ aConst := by
      have hQle : V / 2 ≤ Q := le_of_lt hVhalf
      calc (A : ℝ) * (V / 2) * Y * X ^ aConst
          = ((A : ℝ) * (V / 2)) * (Y * X ^ aConst) := by ring
        _ ≤ ((A : ℝ) * Q) * (Y * X ^ aConst) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hQle hA_nonneg
        _ = (A : ℝ) * Q * Y * X ^ aConst := by ring
    have h2 : (A : ℝ) * (V / 2) * Y * X ^ aConst ≤ 2 * (X + 1) :=
      le_trans h1 hprodeq
    have hX1le : X + 1 ≤ 2 * X := by linarith
    have hdouble : (A : ℝ) * Y * (V * X ^ aConst) =
        2 * ((A : ℝ) * (V / 2) * Y * X ^ aConst) := by ring
    nlinarith only [hdouble, h2, hX1le]
  have hAY_le_8V : (A : ℝ) * Y ≤ 8 * V := by
    have hVXa_pos : 0 < V * X ^ aConst := mul_pos hVpos hXa_pos
    have hXeq : X = V * V * X ^ aConst := by
      dsimp [V]
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      have hexp : (1 - aConst) / 2 + (1 - aConst) / 2 + aConst = 1 := by
        unfold aConst; ring
      rw [hexp, Real.rpow_one]
    have hdiv : (A : ℝ) * Y ≤ 8 * X / (V * X ^ aConst) := by
      rw [le_div_iff₀ hVXa_pos]
      exact hAY_prod
    have hquot : 8 * X / (V * X ^ aConst) = 8 * V := by
      have hnum : X = (V * X ^ aConst) * V := by
        calc X = V * V * X ^ aConst := hXeq
          _ = (V * X ^ aConst) * V := by ring
      have hdiv : X / (V * X ^ aConst) = V := by
        rw [div_eq_iff (mul_pos hVpos hXa_pos).ne']
        calc X = (V * X ^ aConst) * V := hnum
          _ = V * (V * X ^ aConst) := by ring
      calc 8 * X / (V * X ^ aConst) = 8 * (X / (V * X ^ aConst)) := by ring
        _ = 8 * V := by rw [hdiv]
    linarith [hdiv, hquot]
  -- bound 8(Cbig+1) log^2 <= X^(a/6)
  have hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60) := by
    have hmem : 8 * (32 * C_pp + 1) ≤ hconstVal := by
      dsimp [hconstVal]
      have hcp : 0 < CpConst := CpConst_pos
      have hcpp : 0 < C_pp := hCpp_pos
      have hK : 0 ≤ K5' := hK5'_nonneg
      linarith
    exact le_trans hmem hconst_le
  have hlogsq_le_small : (Real.log X) ^ 2 ≤ X ^ (aConst / 60) := by
    have hsqnn : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
    nlinarith only [h12log2_small, hsqnn]
  have hsmall_const : 8 * (32 * C_pp + 1) * (Real.log X) ^ 2 ≤ X ^ (aConst / 6 : ℝ) := by
    have h1 : 8 * (32 * C_pp + 1) * (Real.log X) ^ 2 ≤
        X ^ (aConst / 60) * X ^ (aConst / 60) :=
      mul_le_mul hconst_big hlogsq_le_small (sq_nonneg _)
        (Real.rpow_pos_of_pos hXpos _).le
    have h2 : X ^ (aConst / 60) * X ^ (aConst / 60) =
        X ^ (aConst / 60 + aConst / 60 : ℝ) := by rw [Real.rpow_add hXpos]
    have hexp : aConst / 60 + aConst / 60 ≤ aConst / 6 := by unfold aConst; norm_num
    calc 8 * (32 * C_pp + 1) * (Real.log X) ^ 2
        ≤ X ^ (aConst / 60) * X ^ (aConst / 60) := h1
      _ = X ^ (aConst / 60 + aConst / 60 : ℝ) := h2
      _ ≤ X ^ (aConst / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
  exact WilliamsVariants.p211w_top_j5 X C_pp C rfl _ rfl hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound K5' rfl hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal rfl hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hX049_le_Q h2Q_lt hqrange hfiber hP'_base hP'ne hF_notP' qfunAll rfl hqAll_mem hqAll_not hqAll_pos N rfl hNpos hqAll_le_N U rfl p0 hp0prime hp0gtZ hp048 hp0m M rfl hMpos hMgt1 dU rfl L rfl hpdu hdusq Lf rfl Lp rfl hconst_ge1000 h2_small3 hYpos V rfl hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hlogX_le_Y hlogsq1 hlogM_le_Ylog2 hAY_le_8V hconst_big hsmall_const

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
theorem solution :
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
    ∀ (X0_prop : ℝ),
    ∀ (hprop41 : ∀ (X : ℝ), X0_prop ≤ X → ∀ (A M : ℕ), 0 < A → 1 < M → ∀ (hAM : A ∣ M), √X * Real.log ((↑M : ℝ) * X) ≤ X ^ (1 - etaIn) / (↑A : ℝ) → ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p.Coprime M ∧ p % A = A - 1) → X ^ (1 - alphaIn) / (↑A : ℝ) ≤ (↑P.card : ℝ) → ∃ S ⊆ P, (↑P.card : ℝ) / 2 ≤ (↑S.card : ℝ) ∧ have toUnit := fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1; have H := Subgroup.comap (ZMod.unitsMap hAM) (Subgroup.closure {-1}); let D := Subgroup.closure (toUnit '' (↑S : Set ℕ)); D ≤ H ∧ (↑(D.relIndex H) : ℝ) ≤ X ^ deltaIn ∧ (∀ (ψ : ↥D →* ℂˣ), ψ ≠ 1 → (↑S.card : ℝ) * X ^ (-deltaIn) ≤ ∑ p : ↥S, |(↑((ψ : ↥D → ℂˣ) ⟨toUnit (↑p : ℕ), Subgroup.subset_closure (Exists.intro (↑p : ℕ) ⟨p.property, rfl⟩)⟩) : ℂ).arg| / (2 * Real.pi)) ∧ (∀ (g : ↥D), ∃ T ⊆ S, ∏ p ∈ T, toUnit p = (↑g : (ZMod M)ˣ)) ∧ ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → have Covers := fun (f : Fin s → ↥S) => ∀ (g : ↥D), ∃ (T : Finset (Fin s)), ∏ i ∈ T, toUnit (↑(f i) : ℕ) = (↑g : (ZMod M)ˣ); (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter Covers Finset.univ).card : ℝ)),
    ∀ (K5 X5 : ℝ),
    ∀ (hK5bound : ∀ (X : ℝ), X5 ≤ X → ∀ (Q : ℝ), X ^ (0.49 : ℝ) ≤ Q → Q ≤ X → ∀ (s R : ℕ), R = ⌈X ^ 2⌉₊ → ∀ (α : Type) (setup : RowSetup X CpConst s R α) (j : Fin s) (h : Fin (↑j : ℕ) → α), (↑(Finset.filter (fun (q : ℕ) => Nat.Prime q ∧ Q < (↑q : ℝ) ∧ ¬((∀ (ξ : MulChar (ZMod q) ℂ), ξ ≠ 1 → X < ∑ i, ‖1 - (ξ : ZMod q → ℂ) ((↑(rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) * (↑(rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹)‖ ^ 2) ∧ ∀ (E : Finset (Fin R)), (↑E.card : ℝ) ≤ X ^ (0.6 : ℝ) → ∀ (a : ZMod q), a ≠ 0 → ∃ S ⊆ Finset.univ \ E, ∏ i ∈ S, (↑(rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) * (↑(rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹ = a)) (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊)).card : ℝ) ≤ K5 * Q * X ^ (-(0.04 : ℝ))),
    ∀ (K5' : ℝ),
    ∀ (hdef_K5' : K5' = (max K5 0 : ℝ)),
    ∀ (hK5'_nonneg : 0 ≤ K5'),
    ∀ (hK5_le_K5' : K5 ≤ K5'),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    ∀ (hconstVal : ℝ),
    ∀ (hdef_hconstVal : hconstVal = (CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000 : ℝ)),
    ∀ (hX2 : 2 ≤ X),
    ∀ (hXprop : X0_prop ≤ X),
    ∀ (hX5 : X5 ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hP1sub : P1 ⊆ smoothFilter m t B 2 aConst X),
    ∀ (hP2sub : P2 ⊆ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hFcard : X ^ 7 ≤ (↑F.card : ℝ)),
    ∀ (hFlog : Real.log (↑(F.lcm (fun (f : ℕ) => f ^ 2 - 1) : ℕ) : ℝ) ≤ X ^ aConst),
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
    ∀ (h12log2_small : 12 * Real.log X ^ 2 ≤ X ^ (aConst / 60)),
    ∀ (hconst_le : hconstVal ≤ X ^ (aConst / 60)),
    ∀ (hV_gt3 : 3 < X ^ ((1 - aConst) / 2)),
    ∀ (hmarginI : X ^ (1 - alphaIn) + X ^ (0.61 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginDiff : 2 * X ^ (1 - alphaIn) ≤ X ^ (1 - gammaIn)),
    ∀ (hmarginII : 6 * X ^ (0.54 : ℝ) ≤ X ^ (1 - gammaIn)),
    ∀ (hFmargin : X ^ (0.61 : ℝ) ≤ X ^ 7 / 2),
    ∀ (hs_low : X ^ (0.01 : ℝ) ≤ (↑(sCaseII X) : ℝ)),
    ∀ (hs_high : (↑(sCaseII X) : ℝ) ≤ 2 * X ^ (0.01 : ℝ)),
    ∀ (hl_low : X ^ (0.02 : ℝ) ≤ (↑(LCaseII X) : ℝ)),
    ∀ (hl_high : (↑(LCaseII X) : ℝ) ≤ 2 * X ^ (0.02 : ℝ)),
    ∀ (hR_high : (↑(RCaseII X) : ℝ) ≤ 2 * X ^ 2),
    ∀ (hX1 : 1 ≤ X),
    ∀ (hXpos : 0 < X),
    ∀ (hlog_nonneg : 0 ≤ Real.log X),
    ∀ (hlog_ge1 : 1 ≤ Real.log X),
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (hlogX_Z : Real.log (X ^ CpConst) = CpConst * Real.log X),
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (P' : Finset ℕ),
    ∀ (hP'subP1 : P' ⊆ P1),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'card : X ^ (1 - gammaIn) / (↑A : ℝ) ≤ (↑P'.card : ℝ)),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (hYgt : X ^ aConst < Y),
    ∀ (hX049_le_Q : X ^ (0.49 : ℝ) ≤ Q),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    ∀ (hprodeq : (↑A : ℝ) * Q * Y * X ^ aConst ≤ 2 * (X + 1)),
    ∀ (hfiber : ∀ (q : ℕ), (↑(Finset.filter (fun (p : ℕ) => qfun p = q) (P')).card : ℝ) ≤ 2 * X / ((↑A : ℝ) * Q)),
    ∀ (hP'_base : ∀ p ∈ P', Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ ∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst),
    ∀ (hP'ne : P'.Nonempty),
    ∀ (hF_notP' : ∀ f ∈ F, f ∉ P'),
    ∀ (qfunAll : ℕ → ℕ),
    ∀ (hdef_qfunAll : qfunAll = (fun x => if x ∈ P' then qfun x else 1 : ℕ → ℕ)),
    ∀ (hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p),
    ∀ (hqAll_not : ∀ x ∉ P', qfunAll x = 1),
    ∀ (hqAll_pos : ∀ (x : ℕ), 0 < qfunAll x),
    ∀ (N : ℕ),
    ∀ (hdef_N : N = (⌊X⌋₊ + 1 : ℕ)),
    ∀ (hNpos : 0 < N),
    ∀ (hqAll_le_N : ∀ (x : ℕ), qfunAll x ≤ N),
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
    ∀ (L : ℕ),
    ∀ (hdef_L : L = (U.lcm dU : ℕ)),
    ∀ (hpdu : ∀ u ∈ U, p0 ≡ u [MOD dU u / 2]),
    ∀ (hdusq : ∀ u ∈ U, dU u ∣ p0 ^ 2 - 1),
    ∀ (hp0logL : Real.log (↑p0 : ℝ) ≤ C_pp * Real.log ((↑(2 * m * L) : ℝ) * X ^ CpConst)),
    ∀ (Lf : ℕ),
    ∀ (hdef_Lf : Lf = (F.lcm fun (f : ℕ) => f ^ 2 - 1 : ℕ)),
    ∀ (Lp : ℕ),
    ∀ (hdef_Lp : Lp = (P'.lcm fun (p : ℕ) => (p ^ 2 - 1) / qfun p : ℕ)),
    ∀ (hLf_pos : 0 < Lf),
    ∀ (hLp_pos : 0 < Lp),
    ∀ (hL_dvd_prod : L ∣ Lf * Lp),
    ∀ (hL_pos : 0 < L),
    ∀ (hconst_ge1000 : 1000 ≤ X ^ (aConst / 60)),
    ∀ (h2_small3 : 2 ≤ X ^ (aConst / 60)),
    ∀ (hYpos : 0 < Y),
    ∀ (V : ℝ),
    ∀ (hdef_V : V = (X ^ ((1 - aConst) / 2) : ℝ)),
    ∀ (hVpos : 0 < V),
    ∀ (hVhalf : V / 2 < Q),
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hPlog_le : Real.log (↑(P'.lcm (fun (p : ℕ) => (p ^ 2 - 1) / qfun p) : ℕ) : ℝ) ≤ 10 * X ^ aConst * Real.log X ^ 2 + Real.log X + 2 * Y * Real.log X),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogarg_eq : Real.log ((↑(2 * m * L) : ℝ) * X ^ CpConst) = Real.log (2 * (↑m : ℝ)) + Real.log (↑L : ℝ) + Real.log (X ^ CpConst)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hCp_le_hconst : CpConst ≤ hconstVal),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hlog2m_le_Y : Real.log (2 * (↑m : ℝ)) ≤ Y),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound K5' hdef_K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hlogX_Z hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hYgt hX049_le_Q h2Q_lt hqrange hprodeq hfiber hP'_base hP'ne hF_notP' qfunAll hdef_qfunAll hqAll_mem hqAll_not hqAll_pos N hdef_N hNpos hqAll_le_N U hdef_U p0 hp0prime hp0gtZ hp048 hp0m M hdef_M hMpos hMgt1 dU hdef_dU L hdef_L hpdu hdusq hp0logL Lf hdef_Lf Lp hdef_Lp hLf_pos hLp_pos hL_dvd_prod hL_pos hconst_ge1000 h2_small3 hYpos V hdef_V hVpos hVhalf hQpos hA_le_X052 hPlog_le hconst_le_0001 hPlog_bound_X hlogLf_le_X hlogarg_eq hlog2m_nonneg hCp_le_hconst hp0log_bridge hlogM_le_0004 hlog2m_le_Y
  subst hdef_C
  subst hdef_K5'
  subst hdef_hconstVal
  subst hdef_qfunAll
  subst hdef_N
  subst hdef_U
  subst hdef_M
  subst hdef_dU
  subst hdef_L
  subst hdef_Lf
  subst hdef_Lp
  subst hdef_V
  exact core_p211w_top_j4 X C_pp G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hlogX_Z hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hYgt hX049_le_Q h2Q_lt hqrange hprodeq hfiber hP'_base hP'ne hF_notP' hqAll_mem hqAll_not hqAll_pos hNpos hqAll_le_N p0 hp0prime hp0gtZ hp048 hp0m hMpos hMgt1 hpdu hdusq hp0logL hLf_pos hLp_pos hL_dvd_prod hL_pos hconst_ge1000 h2_small3 hYpos hVpos hVhalf hQpos hA_le_X052 hPlog_le hconst_le_0001 hPlog_bound_X hlogLf_le_X hlogarg_eq hlog2m_nonneg hCp_le_hconst hp0log_bridge hlogM_le_0004 hlog2m_le_Y
