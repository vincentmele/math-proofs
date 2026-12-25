-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_top_j3

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_j2 :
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
    ∀ (hC_coef_II : C_pp ≤ C - CpConst - 1),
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
    ∀ (hP1_mem : ∀ p ∈ P1, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst) ∧ 2 ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ aConst < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ X ^ bConst) ((p + 1).primeFactors)).card),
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
    ∀ (hYle : Y ≤ 2 * X ^ bConst),
    ∀ (hVhalf_lt_Q : X ^ ((1 - aConst) / 2) / 2 < Q),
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
    ∀ (hXa_ge1 : 1 ≤ X ^ aConst),
    ∀ (hYpos : 0 < Y),
    ∀ (hY_ge1 : 1 ≤ Y),
    G := by
  intro X C_pp C G hG hCpp_pos hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hYgt hYle hVhalf_lt_Q hX049_le_Q h2Q_lt hqrange hprodeq hfiber hP'_base hP'ne hF_notP' qfunAll hqAll_mem hqAll_not hqAll_pos N hNpos hqAll_le_N U p0 hp0prime hp0gtZ hp048 hp0m M hMpos hMgt1 dU L hpdu hdusq hp0logL Lf Lp hLf_pos hLp_pos hL_dvd_prod hL_pos hconst_ge1000 h2_small3 hXa_ge1 hYpos hY_ge1
  subst hG
  let V : ℝ := X ^ ((1 - aConst) / 2)
  have hVpos : 0 < V := Real.rpow_pos_of_pos hXpos _
  have hVhalf : V / 2 < Q := by simpa [V] using hVhalf_lt_Q
  have hQpos : 0 < Q := by
    have hVgt : 0 < V := hVpos
    linarith
  have hQYXa : V / 2 ≤ Q * Y * X ^ aConst := by
    have hQle : V / 2 ≤ Q := le_of_lt hVhalf
    have hYXa : 1 ≤ Y * X ^ aConst := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Y * X ^ aConst :=
            mul_le_mul hY_ge1 hXa_ge1 zero_le_one (le_of_lt hYpos)
    calc V / 2 = (V / 2) * 1 := by ring
      _ ≤ Q * (Y * X ^ aConst) :=
          mul_le_mul hQle hYXa (by linarith [hVpos]) hQpos.le
      _ = Q * Y * X ^ aConst := by ring
  have hAY_aux : (A : ℝ) * (V / 2) ≤ 2 * (X + 1) := by
    have hA_nonneg : 0 ≤ (A : ℝ) := by exact_mod_cast hApos.le
    calc (A : ℝ) * (V / 2) ≤ (A : ℝ) * (Q * Y * X ^ aConst) :=
          mul_le_mul_of_nonneg_left hQYXa hA_nonneg
      _ = (A : ℝ) * Q * Y * X ^ aConst := by ring
      _ ≤ 2 * (X + 1) := hprodeq
  have hXdivV : X / V = X ^ (1 / 2 + aConst / 2 : ℝ) := by
    dsimp [V]
    have hsub := Real.rpow_sub hXpos 1 ((1 - aConst) / 2)
    rw [Real.rpow_one] at hsub
    have hexp : 1 - (1 - aConst) / 2 = 1 / 2 + aConst / 2 := by
      unfold aConst; ring
    rw [hexp] at hsub
    exact hsub.symm
  have hA_le_X052 : (A : ℝ) ≤ X ^ (0.52 : ℝ) := by
    have hAV : (A : ℝ) * V ≤ 8 * X := by
      have h2 : (A : ℝ) * V = 2 * ((A : ℝ) * (V / 2)) := by ring
      have hX1le : X + 1 ≤ 2 * X := by linarith
      nlinarith only [h2, hAY_aux, hX1le]
    have hdiv : (A : ℝ) ≤ 8 * X / V := by
      rw [le_div_iff₀ hVpos]
      exact hAV
    have h8 : (8 : ℝ) ≤ X ^ (aConst / 60) := le_trans (by norm_num) hconst_ge1000
    have hexp_le : aConst / 60 + (1 / 2 + aConst / 2) ≤ (0.52 : ℝ) := by
      unfold aConst; norm_num
    calc (A : ℝ) ≤ 8 * X / V := hdiv
      _ = 8 * (X / V) := by ring
      _ = 8 * X ^ (1 / 2 + aConst / 2 : ℝ) := by rw [hXdivV]
      _ ≤ X ^ (aConst / 60) * X ^ (1 / 2 + aConst / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h8 (Real.rpow_pos_of_pos hXpos _).le
      _ = X ^ (aConst / 60 + (1 / 2 + aConst / 2)) := by
          rw [← Real.rpow_add hXpos]
      _ ≤ X ^ (0.52 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
  have hP'_lcmdata : ∀ p ∈ P', p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      (∀ ℓ ∈ (p - 1).primeFactors, (ℓ : ℝ) ≤ X ^ aConst) ∧
      (qfun p).Prime ∧ qfun p ∣ p + 1 ∧
      (r1 p).Prime ∧ (r2 p).Prime ∧ r1 p ≠ r2 p ∧
      X ^ aConst < (r1 p : ℝ) ∧ (r1 p : ℝ) ≤ Y ∧
      X ^ aConst < (r2 p : ℝ) ∧ (r2 p : ℝ) ≤ Y ∧
      p + 1 = A * qfun p * r1 p * r2 p := by
    intro p hp
    have hb := hP1_mem p (hP'subP1 hp)
    obtain ⟨hqp, hqdiv, hqV, hqnsq, hqmax, hr1p, hr2p, hr12ne, hr1gt, hr1leXb,
      hr2gt, hr2leXb, hYhalf, hYr1le, hYr2le, hp1eq⟩ := hP'props p hp
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2.2.1, hqp, hqdiv, hr1p, hr2p, hr12ne,
      hr1gt, hYr1le, hr2gt, hYr2le, hp1eq⟩
  have hPlog_le := log_lcm_P_caseII_le (P' := P') (A := A) (qfun := qfun)
    (r1 := r1) (r2 := r2) (X := X) (Y := Y) (by linarith) hApos hA_le_X052
    hYpos hY_ge1 hYle hP'_lcmdata
  have hlogX_le_0004 : Real.log X ≤ X ^ (0.0004 : ℝ) := by
    have hexp : aConst / 60 ≤ (0.0004 : ℝ) := by unfold aConst; norm_num
    exact le_trans hlog_small (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
  have hconst_le_0005 : hconstVal ≤ X ^ (0.0005 : ℝ) := by
    have hexp : aConst / 60 ≤ (0.0005 : ℝ) := by unfold aConst; norm_num
    exact le_trans hconst_le (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
  have hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ) := by
    have hexp : aConst / 60 ≤ (0.0001 : ℝ) := by unfold aConst; norm_num
    exact le_trans hconst_le (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
  have hterm1 : 10 * X ^ aConst * (Real.log X) ^ 2 ≤ X ^ (0.0001 : ℝ) := by
    have h12 : 10 * (Real.log X) ^ 2 ≤ 12 * (Real.log X) ^ 2 := by
      have hsqnn : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
      nlinarith
    have hstep : X ^ aConst * (10 * (Real.log X) ^ 2) ≤
        X ^ aConst * X ^ (aConst / 60) :=
      mul_le_mul_of_nonneg_left (le_trans h12 h12log2_small)
        (Real.rpow_pos_of_pos hXpos _).le
    have hprod : X ^ aConst * X ^ (aConst / 60) = X ^ (aConst + aConst / 60) := by
      rw [← Real.rpow_add hXpos]
    have hexp : aConst + aConst / 60 ≤ (0.0001 : ℝ) := by unfold aConst; norm_num
    have hring : 10 * X ^ aConst * (Real.log X) ^ 2 =
        X ^ aConst * (10 * (Real.log X) ^ 2) := by ring
    rw [hring]
    calc X ^ aConst * (10 * (Real.log X) ^ 2)
        ≤ X ^ aConst * X ^ (aConst / 60) := hstep
      _ = X ^ (aConst + aConst / 60) := hprod
      _ ≤ X ^ (0.0001 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
  have hterm2 : Real.log X ≤ X ^ (0.0001 : ℝ) := by
    have hexp : aConst / 60 ≤ (0.0001 : ℝ) := by unfold aConst; norm_num
    exact le_trans hlog_small (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
  have hterm3 : 2 * Y * Real.log X ≤ X ^ (0.0002 : ℝ) := by
    have hYle2 : 2 * Y ≤ 4 * X ^ bConst := by
      have h1 : 2 * Y ≤ 2 * (2 * X ^ bConst) :=
        mul_le_mul_of_nonneg_left hYle (by norm_num)
      linarith
    have hstep1 : 2 * Y * Real.log X ≤ 4 * X ^ bConst * Real.log X :=
      mul_le_mul_of_nonneg_right hYle2 hlog_nonneg
    have h4le : (4 : ℝ) ≤ X ^ (aConst / 60) :=
      le_trans (by norm_num) hconst_ge1000
    have hlogp : Real.log X ≤ X ^ (aConst / 60) := hlog_small
    have hstep2 : 4 * X ^ bConst * Real.log X ≤
        4 * X ^ bConst * X ^ (aConst / 60) :=
      mul_le_mul_of_nonneg_left hlogp (by positivity)
    have hstep3 : 4 * X ^ bConst * X ^ (aConst / 60) ≤
        X ^ (aConst / 60) * X ^ bConst * X ^ (aConst / 60) := by
      have hpos : 0 ≤ X ^ bConst * X ^ (aConst / 60) := by positivity
      calc 4 * X ^ bConst * X ^ (aConst / 60)
          = 4 * (X ^ bConst * X ^ (aConst / 60)) := by ring
        _ ≤ X ^ (aConst / 60) * (X ^ bConst * X ^ (aConst / 60)) :=
            mul_le_mul_of_nonneg_right h4le hpos
        _ = X ^ (aConst / 60) * X ^ bConst * X ^ (aConst / 60) := by ring
    have hstep4 : X ^ (aConst / 60) * X ^ bConst * X ^ (aConst / 60) =
        X ^ (aConst / 60 + bConst + aConst / 60 : ℝ) := by
      have h1 : X ^ (aConst / 60) * X ^ bConst =
          X ^ (aConst / 60 + bConst : ℝ) := by rw [← Real.rpow_add hXpos]
      have h2 : X ^ (aConst / 60 + bConst : ℝ) * X ^ (aConst / 60) =
          X ^ ((aConst / 60 + bConst) + aConst / 60 : ℝ) := by
        rw [← Real.rpow_add hXpos]
      calc X ^ (aConst / 60) * X ^ bConst * X ^ (aConst / 60)
          = (X ^ (aConst / 60) * X ^ bConst) * X ^ (aConst / 60) := by ring
        _ = X ^ (aConst / 60 + bConst : ℝ) * X ^ (aConst / 60) := by rw [h1]
        _ = X ^ ((aConst / 60 + bConst) + aConst / 60 : ℝ) := h2
        _ = X ^ (aConst / 60 + bConst + aConst / 60 : ℝ) := by congr 1
    have hexp_le : aConst / 60 + bConst + aConst / 60 ≤ (0.0002 : ℝ) := by
      unfold aConst bConst; norm_num
    have hstep5 : X ^ (aConst / 60 + bConst + aConst / 60 : ℝ) ≤
        X ^ (0.0002 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
    exact le_trans hstep1 (le_trans hstep2 (le_trans hstep3 (le_trans (le_of_eq hstep4) hstep5)))
  have hPlog_bound_X : Real.log (Lp : ℝ) ≤ X ^ (0.001 : ℝ) := by
    calc Real.log (Lp : ℝ)
        ≤ 10 * X ^ aConst * (Real.log X) ^ 2 + Real.log X +
            2 * Y * Real.log X := hPlog_le
      _ ≤ X ^ (0.0001 : ℝ) + X ^ (0.0001 : ℝ) + X ^ (0.0002 : ℝ) := by
          exact add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ X ^ (0.001 : ℝ) := by
          have h2X01 : 2 * X ^ (0.0001 : ℝ) ≤ X ^ (0.0002 : ℝ) := by
            have hpow : X ^ (0.0001 : ℝ) * X ^ (aConst / 60) =
                X ^ (0.0001 + aConst / 60 : ℝ) := by
              rw [Real.rpow_add hXpos]
            have hexp : (0.0001 + aConst / 60 : ℝ) ≤ 0.0002 := by
              unfold aConst; norm_num
            calc 2 * X ^ (0.0001 : ℝ)
                = X ^ (0.0001 : ℝ) * 2 := by ring
              _ ≤ X ^ (0.0001 : ℝ) * X ^ (aConst / 60) :=
                  mul_le_mul_of_nonneg_left h2_small3
                    (Real.rpow_pos_of_pos hXpos _).le
              _ = X ^ (0.0001 + aConst / 60 : ℝ) := hpow
              _ ≤ X ^ (0.0002 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
          have hsum2 : X ^ (0.0001 : ℝ) + X ^ (0.0001 : ℝ) + X ^ (0.0002 : ℝ) =
              2 * X ^ (0.0001 : ℝ) + X ^ (0.0002 : ℝ) := by ring
          rw [hsum2]
          have h2X02 : 2 * X ^ (0.0002 : ℝ) ≤ X ^ (0.0003 : ℝ) := by
            have hpow : X ^ (0.0002 : ℝ) * X ^ (aConst / 60) =
                X ^ (0.0002 + aConst / 60 : ℝ) := by
              rw [Real.rpow_add hXpos]
            have hexp : (0.0002 + aConst / 60 : ℝ) ≤ 0.0003 := by
              unfold aConst; norm_num
            calc 2 * X ^ (0.0002 : ℝ)
                = X ^ (0.0002 : ℝ) * 2 := by ring
              _ ≤ X ^ (0.0002 : ℝ) * X ^ (aConst / 60) :=
                  mul_le_mul_of_nonneg_left h2_small3
                    (Real.rpow_pos_of_pos hXpos _).le
              _ = X ^ (0.0002 + aConst / 60 : ℝ) := hpow
              _ ≤ X ^ (0.0003 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
          have hle1 : X ^ (0.0001 : ℝ) ≤ X ^ (0.0002 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          have hle2 : X ^ (0.0003 : ℝ) ≤ X ^ (0.001 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          -- 2 X^0.0001 + X^0.0002 ≤ 2 X^0.0002 ≤ X^0.0003
          calc 2 * X ^ (0.0001 : ℝ) + X ^ (0.0002 : ℝ)
              ≤ X ^ (0.0002 : ℝ) + X ^ (0.0002 : ℝ) := by linarith
            _ = 2 * X ^ (0.0002 : ℝ) := by ring
            _ ≤ X ^ (0.0003 : ℝ) := h2X02
            _ ≤ X ^ (0.001 : ℝ) := hle2
  exact WilliamsVariants.p211w_top_j3 X C_pp C rfl _ rfl hCpp_pos hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound K5' rfl hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal rfl hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hlogX_Z hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hYgt hX049_le_Q h2Q_lt hqrange hprodeq hfiber hP'_base hP'ne hF_notP' qfunAll rfl hqAll_mem hqAll_not hqAll_pos N rfl hNpos hqAll_le_N U rfl p0 hp0prime hp0gtZ hp048 hp0m M rfl hMpos hMgt1 dU rfl L rfl hpdu hdusq hp0logL Lf rfl Lp rfl hLf_pos hLp_pos hL_dvd_prod hL_pos hconst_ge1000 h2_small3 hYpos V rfl hVpos hVhalf hQpos hA_le_X052 hPlog_le hconst_le_0005 hconst_le_0001 hPlog_bound_X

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
    ∀ (hC_coef_II : C_pp ≤ C - CpConst - 1),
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
    ∀ (hP1_mem : ∀ p ∈ P1, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst) ∧ 2 ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ aConst < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ X ^ bConst) ((p + 1).primeFactors)).card),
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
    ∀ (hYle : Y ≤ 2 * X ^ bConst),
    ∀ (hVhalf_lt_Q : X ^ ((1 - aConst) / 2) / 2 < Q),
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
    ∀ (hXa_ge1 : 1 ≤ X ^ aConst),
    ∀ (hYpos : 0 < Y),
    ∀ (hY_ge1 : 1 ≤ Y),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound K5' hdef_K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hYgt hYle hVhalf_lt_Q hX049_le_Q h2Q_lt hqrange hprodeq hfiber hP'_base hP'ne hF_notP' qfunAll hdef_qfunAll hqAll_mem hqAll_not hqAll_pos N hdef_N hNpos hqAll_le_N U hdef_U p0 hp0prime hp0gtZ hp048 hp0m M hdef_M hMpos hMgt1 dU hdef_dU L hdef_L hpdu hdusq hp0logL Lf hdef_Lf Lp hdef_Lp hLf_pos hLp_pos hL_dvd_prod hL_pos hconst_ge1000 h2_small3 hXa_ge1 hYpos hY_ge1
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
  exact core_p211w_top_j2 X C_pp G hG hCpp_pos hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hYgt hYle hVhalf_lt_Q hX049_le_Q h2Q_lt hqrange hprodeq hfiber hP'_base hP'ne hF_notP' hqAll_mem hqAll_not hqAll_pos hNpos hqAll_le_N p0 hp0prime hp0gtZ hp048 hp0m hMpos hMgt1 hpdu hdusq hp0logL hLf_pos hLp_pos hL_dvd_prod hL_pos hconst_ge1000 h2_small3 hXa_ge1 hYpos hY_ge1
