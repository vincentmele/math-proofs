-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_top_j6

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_j5 :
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
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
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
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (P' : Finset ℕ),
    ∀ (hP'subP1 : P' ⊆ P1),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'card : X ^ (1 - gammaIn) / (↑A : ℝ) ≤ (↑P'.card : ℝ)),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (hX049_le_Q : X ^ (0.49 : ℝ) ≤ Q),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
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
    let Lf : ℕ := F.lcm fun (f : ℕ) => f ^ 2 - 1;
    let Lp : ℕ := P'.lcm fun (p : ℕ) => (p ^ 2 - 1) / qfun p;
    ∀ (hconst_ge1000 : 1000 ≤ X ^ (aConst / 60)),
    ∀ (h2_small3 : 2 ≤ X ^ (aConst / 60)),
    ∀ (hYpos : 0 < Y),
    let V : ℝ := X ^ ((1 - aConst) / 2);
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hlogX_le_Y : Real.log X ≤ Y),
    ∀ (hlogsq1 : 1 ≤ Real.log X ^ 2),
    ∀ (hlogM_le_Ylog2 : Real.log (↑M : ℝ) ≤ 32 * C_pp * Y * Real.log X ^ 2),
    ∀ (hAY_le_8V : (↑A : ℝ) * Y ≤ 8 * V),
    ∀ (hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60)),
    ∀ (hsmall_const : 8 * (32 * C_pp + 1) * Real.log X ^ 2 ≤ X ^ (aConst / 6)),
    G := by
  intro X C_pp C G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hX049_le_Q h2Q_lt hqrange hfiber hP'_base hP'ne hF_notP' qfunAll hqAll_mem hqAll_not hqAll_pos N hNpos hqAll_le_N U p0 hp0prime hp0gtZ hp048 hp0m M hMpos hMgt1 dU L hpdu hdusq Lf Lp hconst_ge1000 h2_small3 hYpos V hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hlogX_le_Y hlogsq1 hlogM_le_Ylog2 hAY_le_8V hconst_big hsmall_const
  subst hG
  have hcond43 : Real.sqrt X * Real.log ((M : ℝ) * X) ≤
      X ^ (1 - etaIn) / (A : ℝ) := by
    have hAposR : (0 : ℝ) < A := by exact_mod_cast hApos
    have hlogMX_eq : Real.log ((M : ℝ) * X) = Real.log (M : ℝ) + Real.log X := by
      rw [Real.log_mul (by exact_mod_cast hMpos.ne') hXpos.ne']
    have hlogX_le_Ylog2 : Real.log X ≤ Y * (Real.log X) ^ 2 := by
      have h := hlogX_le_Y
      calc Real.log X ≤ Y := h
        _ = Y * 1 := by ring
        _ ≤ Y * (Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_left hlogsq1 hYpos.le
    have hlogMX_le : Real.log ((M : ℝ) * X) ≤
        (32 * C_pp + 1) * Y * (Real.log X) ^ 2 := by
      rw [hlogMX_eq]
      calc Real.log (M : ℝ) + Real.log X
          ≤ (32 * C_pp) * Y * (Real.log X) ^ 2 + Y * (Real.log X) ^ 2 :=
              add_le_add hlogM_le_Ylog2 hlogX_le_Ylog2
        _ = (32 * C_pp + 1) * Y * (Real.log X) ^ 2 := by ring
    have hsqrt : Real.sqrt X = X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow X
    have hstepV : V * Real.sqrt X = X ^ (1 - aConst / 2 : ℝ) := by
      dsimp [V]
      rw [hsqrt, ← Real.rpow_add hXpos]
      congr 1
      unfold aConst; ring
    have hlogM_nonneg : 0 ≤ Real.log ((M : ℝ) * X) := by
      apply Real.log_nonneg
      have hMge1 : (1 : ℝ) ≤ M := by exact_mod_cast hMgt1.le
      have hXge1 : (1 : ℝ) ≤ X := hX1
      have hprod1 : (1 : ℝ) ≤ (M : ℝ) * X := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (M : ℝ) * X := mul_le_mul hMge1 hXge1 zero_le_one (by linarith)
      linarith
    have hnoA : (A : ℝ) * (Real.sqrt X * Real.log ((M : ℝ) * X)) ≤ X ^ (1 - etaIn) := by
      have h1 : (A : ℝ) * (Real.sqrt X * Real.log ((M : ℝ) * X)) ≤
          (A : ℝ) * (Real.sqrt X * ((32 * C_pp + 1) * Y * (Real.log X) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hAposR.le
        exact mul_le_mul_of_nonneg_left hlogMX_le (Real.sqrt_nonneg X)
      have h2 : (A : ℝ) * (Real.sqrt X * ((32 * C_pp + 1) * Y * (Real.log X) ^ 2)) =
          (32 * C_pp + 1) * ((A : ℝ) * Y) * (Real.sqrt X * (Real.log X) ^ 2) := by
        ring
      have h3 : (32 * C_pp + 1) * ((A : ℝ) * Y) * (Real.sqrt X * (Real.log X) ^ 2) ≤
          (32 * C_pp + 1) * (8 * V) * (Real.sqrt X * (Real.log X) ^ 2) := by
        have hAYnn : 0 ≤ (A : ℝ) * Y :=
          mul_nonneg hAposR.le hYpos.le
        have h2pos : 0 ≤ Real.sqrt X * (Real.log X) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAY_le_8V
          (by have := hCpp_pos; positivity)) h2pos
      have h4 : (32 * C_pp + 1) * (8 * V) * (Real.sqrt X * (Real.log X) ^ 2) =
          8 * (32 * C_pp + 1) * (V * Real.sqrt X) * (Real.log X) ^ 2 := by ring
      have h5 : 8 * (32 * C_pp + 1) * (V * Real.sqrt X) * (Real.log X) ^ 2 =
          8 * (32 * C_pp + 1) * X ^ (1 - aConst / 2 : ℝ) * (Real.log X) ^ 2 := by
        rw [hstepV]
      have h6 : 8 * (32 * C_pp + 1) * X ^ (1 - aConst / 2 : ℝ) * (Real.log X) ^ 2 ≤
          X ^ (1 - aConst / 2 : ℝ) * X ^ (aConst / 6 : ℝ) := by
        have hrearr : 8 * (32 * C_pp + 1) * X ^ (1 - aConst / 2 : ℝ) * (Real.log X) ^ 2 =
            X ^ (1 - aConst / 2 : ℝ) *
              (8 * (32 * C_pp + 1) * (Real.log X) ^ 2) := by ring
        rw [hrearr]
        exact mul_le_mul_of_nonneg_left hsmall_const
          (Real.rpow_pos_of_pos hXpos _).le
      have h7 : X ^ (1 - aConst / 2 : ℝ) * X ^ (aConst / 6 : ℝ) =
          X ^ (1 - aConst / 2 + aConst / 6 : ℝ) := by rw [Real.rpow_add hXpos]
      have hexp_target : 1 - aConst / 2 + aConst / 6 = 1 - etaIn := by
        unfold etaIn; ring
      have h8 : X ^ (1 - aConst / 2 + aConst / 6 : ℝ) ≤ X ^ (1 - etaIn) := by
        rw [hexp_target]
      calc (A : ℝ) * (Real.sqrt X * Real.log ((M : ℝ) * X))
          ≤ (A : ℝ) * (Real.sqrt X * ((32 * C_pp + 1) * Y * (Real.log X) ^ 2)) := h1
        _ = (32 * C_pp + 1) * ((A : ℝ) * Y) * (Real.sqrt X * (Real.log X) ^ 2) := h2
        _ ≤ (32 * C_pp + 1) * (8 * V) * (Real.sqrt X * (Real.log X) ^ 2) := h3
        _ = 8 * (32 * C_pp + 1) * (V * Real.sqrt X) * (Real.log X) ^ 2 := h4
        _ = 8 * (32 * C_pp + 1) * X ^ (1 - aConst / 2 : ℝ) * (Real.log X) ^ 2 := h5
        _ ≤ X ^ (1 - aConst / 2 : ℝ) * X ^ (aConst / 6 : ℝ) := h6
        _ = X ^ (1 - aConst / 2 + aConst / 6 : ℝ) := h7
        _ ≤ X ^ (1 - etaIn) := by rw [hexp_target]
    rw [le_div_iff₀ hAposR]
    -- goal sqrtX*logMX * A ≤ ...
    simpa [mul_comm, mul_left_comm, mul_assoc] using hnoA


  -- deletion sizes after M
  have hAposR : (0 : ℝ) < A := by exact_mod_cast hApos
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM_le01 : Real.log (M : ℝ) ≤ X ^ (0.01 : ℝ) := by
    exact le_trans hlogM_le_0004
      (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (0.004 : ℝ) ≤ 0.01))
  have hω_bound := G2b4.omega_le_rpow_of_log_bound (M := M) hMpos hlogM_le01
  have h2_le_X01 : (2 : ℝ) ≤ X ^ (0.01 : ℝ) := by
    have h2 := le_trans (by norm_num : (2 : ℝ) ≤ 1000) hconst_ge1000
    have hexp : aConst / 60 ≤ (0.01 : ℝ) := by unfold aConst; norm_num
    exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
  have hω_le02 : (M.primeFactors.card : ℝ) ≤ X ^ (0.02 : ℝ) := by
    have hstep1 : X ^ (0.01 : ℝ) / Real.log 2 ≤ 2 * X ^ (0.01 : ℝ) := by
      rw [div_le_iff₀ hlog2pos]
      have hlog2ge : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hpowpos : 0 ≤ X ^ (0.01 : ℝ) := (Real.rpow_pos_of_pos hXpos _).le
      calc X ^ (0.01 : ℝ) = X ^ (0.01 : ℝ) * 1 := by ring
        _ ≤ X ^ (0.01 : ℝ) * (2 * Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog2ge hpowpos
        _ = 2 * X ^ (0.01 : ℝ) * Real.log 2 := by ring
    have hstep2 : 2 * X ^ (0.01 : ℝ) ≤ X ^ (0.02 : ℝ) := by
      have hprop : X ^ (0.01 : ℝ) * X ^ (0.01 : ℝ) = X ^ (0.02 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc 2 * X ^ (0.01 : ℝ) = X ^ (0.01 : ℝ) * 2 := by ring
        _ ≤ X ^ (0.01 : ℝ) * X ^ (0.01 : ℝ) :=
            mul_le_mul_of_nonneg_left h2_le_X01 (Real.rpow_pos_of_pos hXpos _).le
        _ = X ^ (0.02 : ℝ) := hprop
    exact le_trans hω_bound (le_trans hstep1 hstep2)
  have hω_le061 : (M.primeFactors.card : ℝ) ≤ X ^ (0.61 : ℝ) :=
    le_trans hω_le02 (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  let Kq : ℝ := 2 * X / ((A : ℝ) * Q)
  let Bprime : ℝ := K5' * Q * X ^ (-(0.04 : ℝ))
  let Pdel : Finset ℕ := P'.filter (fun p => Nat.Coprime p M ∧ Nat.Coprime (qfun p) M)
  let Fdel : Finset ℕ := F.filter (fun f => Nat.Coprime f M)
  have hKq_eq : Kq = 2 * X / ((A : ℝ) * Q) := rfl
  have hKq_le : Kq ≤ 2 * X ^ (0.51 : ℝ) / (A : ℝ) := by
    have hQge : X ^ (0.49 : ℝ) ≤ Q := hX049_le_Q
    have hQge_pos : 0 < X ^ (0.49 : ℝ) := Real.rpow_pos_of_pos hXpos _
    have hden : (A : ℝ) * X ^ (0.49 : ℝ) ≤ (A : ℝ) * Q :=
      mul_le_mul_of_nonneg_left hQge hAposR.le
    have hdenpos : 0 < (A : ℝ) * X ^ (0.49 : ℝ) := mul_pos hAposR hQge_pos
    have h1 : 2 * X / ((A : ℝ) * Q) ≤ 2 * X / ((A : ℝ) * X ^ (0.49 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hdenpos hden
    have hXpow : X / X ^ (0.49 : ℝ) = X ^ (0.51 : ℝ) := by
      have hsub := Real.rpow_sub hXpos 1 (0.49 : ℝ)
      rw [Real.rpow_one] at hsub
      have hexp : 1 - (0.49 : ℝ) = 0.51 := by norm_num
      rw [hexp] at hsub
      exact hsub.symm
    have h2 : 2 * X / ((A : ℝ) * X ^ (0.49 : ℝ)) =
        2 * X ^ (0.51 : ℝ) / (A : ℝ) := by
      calc 2 * X / ((A : ℝ) * X ^ (0.49 : ℝ))
          = 2 * (X / X ^ (0.49 : ℝ)) / (A : ℝ) := by
            field_simp [hAposR.ne', hQge_pos.ne']
        _ = 2 * X ^ (0.51 : ℝ) / (A : ℝ) := by rw [hXpow]
    calc Kq = 2 * X / ((A : ℝ) * Q) := hKq_eq
      _ ≤ 2 * X / ((A : ℝ) * X ^ (0.49 : ℝ)) := h1
      _ = 2 * X ^ (0.51 : ℝ) / (A : ℝ) := h2
  have hKq_nonneg : 0 ≤ Kq := by
    dsimp [Kq]
    exact div_nonneg (by positivity) (mul_pos hAposR hQpos).le
  have hAKq_eq : (A : ℝ) * Kq = 2 * X / Q := by
    rw [hKq_eq]
    field_simp [hAposR.ne', hQpos.ne']
  have hAKq_le : (A : ℝ) * Kq ≤ 2 * X ^ (0.51 : ℝ) := by
    have hXdivQ : X / Q ≤ X ^ (0.51 : ℝ) := by
      rw [div_le_iff₀ hQpos]
      have hmul := mul_le_mul_of_nonneg_left hX049_le_Q
        (Real.rpow_pos_of_pos hXpos (0.51 : ℝ)).le
      have hpow : X ^ (0.51 : ℝ) * X ^ (0.49 : ℝ) = X := by
        rw [← Real.rpow_add hXpos]
        have : (0.51 : ℝ) + 0.49 = 1 := by norm_num
        rw [this, Real.rpow_one]
      linarith
    calc (A : ℝ) * Kq = 2 * X / Q := hAKq_eq
      _ = 2 * (X / Q) := by ring
      _ ≤ 2 * X ^ (0.51 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hXdivQ (by norm_num)
  have hQleX : Q ≤ X := by
    linarith [h2Q_lt, hQpos]
  have hdel : (M.primeFactors.card : ℝ) + (M.primeFactors.card : ℝ) * Kq ≤
      X ^ (1 - gammaIn) / (A : ℝ) - X ^ (1 - alphaIn) / (A : ℝ) := by
    have hωnn : 0 ≤ (M.primeFactors.card : ℝ) := by positivity
    have hAω : (A : ℝ) * (M.primeFactors.card : ℝ) ≤ X ^ (0.54 : ℝ) := by
      have hprod := mul_le_mul hA_le_X052 hω_le02 hωnn
        (Real.rpow_pos_of_pos hXpos (0.52 : ℝ)).le
      have hpow : X ^ (0.52 : ℝ) * X ^ (0.02 : ℝ) = X ^ (0.54 : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      exact le_trans hprod (le_of_eq hpow)
    have hAKqω : (A : ℝ) * ((M.primeFactors.card : ℝ) * Kq) ≤
        2 * X ^ (0.54 : ℝ) := by
      have h1 : (A : ℝ) * ((M.primeFactors.card : ℝ) * Kq) =
          (M.primeFactors.card : ℝ) * ((A : ℝ) * Kq) := by ring
      rw [h1]
      have hAKq_nn : 0 ≤ (A : ℝ) * Kq := mul_nonneg hAposR.le hKq_nonneg
      have hprod : (M.primeFactors.card : ℝ) * ((A : ℝ) * Kq) ≤
          X ^ (0.02 : ℝ) * (2 * X ^ (0.51 : ℝ)) := by
        calc (M.primeFactors.card : ℝ) * ((A : ℝ) * Kq)
            ≤ X ^ (0.02 : ℝ) * ((A : ℝ) * Kq) :=
              mul_le_mul_of_nonneg_right hω_le02 hAKq_nn
          _ ≤ X ^ (0.02 : ℝ) * (2 * X ^ (0.51 : ℝ)) :=
              mul_le_mul_of_nonneg_left hAKq_le (by positivity)
      have hpow : X ^ (0.02 : ℝ) * (2 * X ^ (0.51 : ℝ)) = 2 * X ^ (0.53 : ℝ) := by
        have hmul : X ^ (0.02 : ℝ) * X ^ (0.51 : ℝ) = X ^ (0.53 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc X ^ (0.02 : ℝ) * (2 * X ^ (0.51 : ℝ))
            = 2 * (X ^ (0.02 : ℝ) * X ^ (0.51 : ℝ)) := by ring
          _ = 2 * X ^ (0.53 : ℝ) := by rw [hmul]
      have h53 : 2 * X ^ (0.53 : ℝ) ≤ 2 * X ^ (0.54 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by norm_num)
      exact le_trans hprod (le_trans (le_of_eq hpow) h53)
    have hsumA : (A : ℝ) * ((M.primeFactors.card : ℝ) +
        (M.primeFactors.card : ℝ) * Kq) ≤ 3 * X ^ (0.54 : ℝ) := by
      have hrew : (A : ℝ) * ((M.primeFactors.card : ℝ) +
          (M.primeFactors.card : ℝ) * Kq) =
          (A : ℝ) * (M.primeFactors.card : ℝ) +
            (A : ℝ) * ((M.primeFactors.card : ℝ) * Kq) := by ring
      rw [hrew]
      linarith [hAω, hAKqω]
    have hdiff : 3 * X ^ (0.54 : ℝ) ≤ X ^ (1 - gammaIn) - X ^ (1 - alphaIn) := by
      linarith [hmarginII, hmarginDiff]
    have hRHS : (A : ℝ) * (X ^ (1 - gammaIn) / (A : ℝ) -
        X ^ (1 - alphaIn) / (A : ℝ)) = X ^ (1 - gammaIn) - X ^ (1 - alphaIn) := by
      field_simp [hAposR.ne']
    have hAineq : (A : ℝ) * ((M.primeFactors.card : ℝ) +
        (M.primeFactors.card : ℝ) * Kq) ≤
        (A : ℝ) * (X ^ (1 - gammaIn) / (A : ℝ) -
          X ^ (1 - alphaIn) / (A : ℝ)) := by
      rw [hRHS]
      exact le_trans hsumA hdiff
    exact le_of_mul_le_mul_left hAineq hAposR
  exact WilliamsVariants.p211w_top_j6 X C_pp C rfl _ rfl hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound K5' rfl hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal rfl hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hX049_le_Q h2Q_lt hqrange hfiber hP'_base hP'ne hF_notP' qfunAll rfl hqAll_mem hqAll_not hqAll_pos N rfl hNpos hqAll_le_N U rfl p0 hp0prime hp0gtZ hp048 hp0m M rfl hMpos hMgt1 dU rfl L rfl hpdu hdusq Lf rfl Lp rfl hconst_ge1000 h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hcond43 hAposR h2_le_X01 hω_le061 Kq rfl Bprime rfl Pdel rfl Fdel rfl hKq_nonneg hQleX hdel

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
    ∀ (hX16 : 16 ≤ X),
    ∀ (hlog_small : Real.log X ≤ X ^ (aConst / 60)),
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
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (P' : Finset ℕ),
    ∀ (hP'subP1 : P' ⊆ P1),
    ∀ (A : ℕ),
    ∀ (hApos : 0 < A),
    ∀ (Q Y : ℝ),
    ∀ (qfun r1 r2 : ℕ → ℕ),
    ∀ (hP'card : X ^ (1 - gammaIn) / (↑A : ℝ) ≤ (↑P'.card : ℝ)),
    ∀ (hP'props : ∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p),
    ∀ (hX049_le_Q : X ^ (0.49 : ℝ) ≤ Q),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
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
    ∀ (Lf : ℕ),
    ∀ (hdef_Lf : Lf = (F.lcm fun (f : ℕ) => f ^ 2 - 1 : ℕ)),
    ∀ (Lp : ℕ),
    ∀ (hdef_Lp : Lp = (P'.lcm fun (p : ℕ) => (p ^ 2 - 1) / qfun p : ℕ)),
    ∀ (hconst_ge1000 : 1000 ≤ X ^ (aConst / 60)),
    ∀ (h2_small3 : 2 ≤ X ^ (aConst / 60)),
    ∀ (hYpos : 0 < Y),
    ∀ (V : ℝ),
    ∀ (hdef_V : V = (X ^ ((1 - aConst) / 2) : ℝ)),
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hlogX_le_Y : Real.log X ≤ Y),
    ∀ (hlogsq1 : 1 ≤ Real.log X ^ 2),
    ∀ (hlogM_le_Ylog2 : Real.log (↑M : ℝ) ≤ 32 * C_pp * Y * Real.log X ^ 2),
    ∀ (hAY_le_8V : (↑A : ℝ) * Y ≤ 8 * V),
    ∀ (hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60)),
    ∀ (hsmall_const : 8 * (32 * C_pp + 1) * Real.log X ^ 2 ≤ X ^ (aConst / 6)),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound K5' hdef_K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hX049_le_Q h2Q_lt hqrange hfiber hP'_base hP'ne hF_notP' qfunAll hdef_qfunAll hqAll_mem hqAll_not hqAll_pos N hdef_N hNpos hqAll_le_N U hdef_U p0 hp0prime hp0gtZ hp048 hp0m M hdef_M hMpos hMgt1 dU hdef_dU L hdef_L hpdu hdusq Lf hdef_Lf Lp hdef_Lp hconst_ge1000 h2_small3 hYpos V hdef_V hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hlogX_le_Y hlogsq1 hlogM_le_Ylog2 hAY_le_8V hconst_big hsmall_const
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
  exact core_p211w_top_j5 X C_pp G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hX049_le_Q h2Q_lt hqrange hfiber hP'_base hP'ne hF_notP' hqAll_mem hqAll_not hqAll_pos hNpos hqAll_le_N p0 hp0prime hp0gtZ hp048 hp0m hMpos hMgt1 hpdu hdusq hconst_ge1000 h2_small3 hYpos hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hlogX_le_Y hlogsq1 hlogM_le_Ylog2 hAY_le_8V hconst_big hsmall_const
