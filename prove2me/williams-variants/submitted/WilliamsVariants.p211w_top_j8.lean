-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_top_j9

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_j8 :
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
    ∀ (hX5 : X5 ≤ X),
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
    ∀ (hX049_le_Q : X ^ (0.49 : ℝ) ≤ Q),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    ∀ (hfiber : ∀ (q : ℕ), (↑(Finset.filter (fun (p : ℕ) => qfun p = q) (P')).card : ℝ) ≤ 2 * X / ((↑A : ℝ) * Q)),
    let qfunAll : ℕ → ℕ := fun x => if x ∈ P' then qfun x else 1;
    ∀ (hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p),
    ∀ (hqAll_pos : ∀ (x : ℕ), 0 < qfunAll x),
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
    ∀ (hpdu : ∀ u ∈ U, p0 ≡ u [MOD dU u / 2]),
    let Lf : ℕ := F.lcm fun (f : ℕ) => f ^ 2 - 1;
    let Lp : ℕ := P'.lcm fun (p : ℕ) => (p ^ 2 - 1) / qfun p;
    ∀ (h2_small3 : 2 ≤ X ^ (aConst / 60)),
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60)),
    ∀ (hAposR : 0 < (↑A : ℝ)),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    let Kq : ℝ := 2 * X / ((↑A : ℝ) * Q);
    let Bprime : ℝ := K5' * Q * X ^ (-(0.04 : ℝ));
    let Pdel : Finset ℕ := (Finset.filter (fun (p : ℕ) => p.Coprime M ∧ (qfun p).Coprime M) (P'));
    let Fdel : Finset ℕ := (Finset.filter (fun (f : ℕ) => f.Coprime M) (F));
    ∀ (hKq_nonneg : 0 ≤ Kq),
    ∀ (hQleX : Q ≤ X),
    ∀ (hFdel_size : X ^ 7 / 2 ≤ (↑Fdel.card : ℝ)),
    ∀ (hA_dvd_M : A ∣ M),
    ∀ (S : Finset ℕ),
    ∀ (hSsub : S ⊆ Pdel),
    ∀ (hDH : Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) ≤ Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1})),
    ∀ (hrel : (↑((Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ))).relIndex (Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1}))) : ℝ) ≤ X ^ deltaIn),
    ∀ (hdraw : ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter (fun (f : Fin s → ↥S) => ∀ (g : ↥(Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)))), ∃ T, (∏ i ∈ T, if h : (↑(f i) : ℕ).Coprime M then ZMod.unitOfCoprime (↑(f i) : ℕ) h else 1) = (↑g : (ZMod M)ˣ)) Finset.univ).card : ℝ)),
    ∀ (hScard_lower : X ^ (1 - alphaIn) / (2 * (↑A : ℝ)) ≤ (↑S.card : ℝ)),
    ∀ (hScard_posR : 0 < (↑S.card : ℝ)),
    ∀ (hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X),
    ∀ (hFsub_bridge : ∀ f ∈ Fdel, f ∈ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hSdel : ∀ p ∈ S, p.Coprime M ∧ (qfunAll p).Coprime M),
    ∀ (hFcopM : ∀ f ∈ Fdel, f.Coprime M),
    ∀ (hFdvdM : ∀ f ∈ Fdel, f ^ 2 - 1 ∣ M),
    ∀ (hp0Fmod : ∀ f ∈ Fdel, p0 ≡ f [MOD (f ^ 2 - 1) / 2]),
    ∀ (hp0PdvdM : ∀ p ∈ S, dU p ∣ M),
    let s : ℕ := sCaseII X;
    let R : ℕ := RCaseII X;
    let Lb : ℕ := LCaseII X;
    ∀ (hs_low' : X ^ (0.01 : ℝ) ≤ (↑s : ℝ)),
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
    let setup : RowSetup X CpConst s R ℕ := { blocks := Bfun, M := M, qfun := qfunAll, hMpos := hMpos, hqpos := hqAll_pos, hblockPrime := hsetup_Prime, hblockRange := hsetup_Range, hblockCard := hsetup_Card, hblockColl := hsetup_Coll, hblockCoprime := hsetup_Coprime, hblockDisj := hsetup_Disj };
    ∀ (hSpos : 0 < S.card),
    ∀ (hBprime_nonneg : 0 ≤ Bprime),
    ∀ (hfiber_S : ∀ (q : ℕ), (↑(Finset.filter (fun (x : ↥S) => setup.qfun (↑x : ℕ) = q) Finset.univ).card : ℝ) ≤ Kq),
    G := by
  intro X C_pp C G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 hK5bound K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hX2 hX5 P1 P2 F hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X P' A hApos Q Y qfun r1 r2 hP'props hX049_le_Q h2Q_lt hqrange hfiber qfunAll hqAll_mem hqAll_pos U p0 hp0prime hp0gtZ hp048 hp0m M hMpos hMgt1 dU hpdu Lf Lp h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hAposR h2_le_X01 Kq Bprime Pdel Fdel hKq_nonneg hQleX hFdel_size hA_dvd_M S hSsub hDH hrel hdraw hScard_lower hScard_posR hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s R Lb hs_low' hs_high' hsRL_le_X3 Bfun hBsub hBcard hR_eq hsetup_Prime hsetup_Range hsetup_Card hsetup_Coll hsetup_Coprime hsetup_Disj setup hSpos hBprime_nonneg hfiber_S
  subst hG
  have hqmem : ∀ x ∈ S, setup.qfun x ∈ G2b4.baseBadPrimes Q := by
    intro x hx
    have hxDel := hSsub hx
    have hxP' : x ∈ P' := (Finset.mem_filter.mp hxDel).1
    have hqval : setup.qfun x = qfun x := by
      change qfunAll x = qfun x
      exact hqAll_mem x hxP'
    rw [hqval]
    obtain ⟨hqp, hqdiv, hqV, hqnsq, hqmax, hr1p, hr2p, hr12, hr1gt, hr1le,
      hr2gt, hr2le, hYhalf, hYr1, hYr2, hp1eq⟩ := hP'props x hxP'
    have hqQ := hqrange x hxP'
    have hlo_floor : ⌊Q⌋₊ < qfun x := by
      have hfloor_le : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQpos.le
      have hreal : ((⌊Q⌋₊ : ℕ) : ℝ) < (qfun x : ℝ) := by
        linarith only [hfloor_le, hqQ.1]
      exact_mod_cast hreal
    have hhi_floor : qfun x ≤ ⌊2 * Q⌋₊ := by
      apply Nat.le_floor
      exact hqQ.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hlo_floor, hhi_floor⟩, hqp, hqQ.1⟩
  have hrowbad : ∀ (j : Fin s) (h : Fin j.val → ℕ),
      (((G2b4.baseBadPrimes Q).filter
        (fun q => ¬ G2b4.rowGoodClause setup j h q)).card : ℝ) ≤ Bprime := by
    intro j h
    have hraw := hK5bound X hX5 Q hX049_le_Q hQleX s R hR_eq ℕ setup j h
    let RightSet : Finset ℕ := (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ =>
      q.Prime ∧ Q < (q : ℝ) ∧ ¬
        ((∀ ξ : MulChar (ZMod q) ℂ, ξ ≠ 1 →
          X < ∑ i : Fin R, ‖1 - ξ
            (((G2b4.rowRatio setup.M setup.qfun setup.blocks j h i).num : ZMod q) *
              ((G2b4.rowRatio setup.M setup.qfun setup.blocks j h i).den : ZMod q)⁻¹)‖ ^ 2) ∧
          (∀ E : Finset (Fin R), (E.card : ℝ) ≤ X ^ (0.6 : ℝ) →
            ∀ a : ZMod q, a ≠ 0 →
              ∃ T : Finset (Fin R), T ⊆ Finset.univ \ E ∧
                ∏ i ∈ T, (((G2b4.rowRatio setup.M setup.qfun setup.blocks j h i).num :
                    ZMod q) *
                  ((G2b4.rowRatio setup.M setup.qfun setup.blocks j h i).den :
                    ZMod q)⁻¹) = a)))
    have hsub : (G2b4.baseBadPrimes Q).filter
        (fun q => ¬ G2b4.rowGoodClause setup j h q) ⊆ RightSet := by
      intro q hq
      obtain ⟨hqmem, hnot⟩ := Finset.mem_filter.mp hq
      obtain ⟨hIoc, hpred⟩ := Finset.mem_filter.mp hqmem
      obtain ⟨hprime, hQlt⟩ := hpred
      refine Finset.mem_filter.mpr ⟨hIoc, hprime, hQlt, ?_⟩
      intro hinner
      exact hnot (by simpa [G2b4.rowGoodClause] using hinner)
    have hcard_le : (((G2b4.baseBadPrimes Q).filter
        (fun q => ¬ G2b4.rowGoodClause setup j h q)).card : ℝ) ≤ (RightSet.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hraw' : (RightSet.card : ℝ) ≤ K5 * Q * X ^ (-(0.04 : ℝ)) := by
      simpa [RightSet] using hraw
    have hmulK : K5 * Q ≤ K5' * Q :=
      mul_le_mul_of_nonneg_right hK5_le_K5' hQpos.le
    have hbound2 : K5 * Q * X ^ (-(0.04 : ℝ)) ≤
        K5' * Q * X ^ (-(0.04 : ℝ)) :=
      mul_le_mul_of_nonneg_right hmulK (Real.rpow_pos_of_pos hXpos _).le
    exact le_trans hcard_le (le_trans hraw' hbound2)
  have hsum : gammaCov + ∑ j : Fin s,
      (Bprime * Kq + ((j.val : ℝ) * Kq)) / (S.card : ℝ) < 1 := by
    have hSposR : 0 < (S.card : ℝ) := hScard_posR
    have hterm : ∀ j : Fin s,
        (Bprime * Kq + ((j.val : ℝ) * Kq)) / (S.card : ℝ) ≤
        (Bprime * Kq + ((s : ℝ) * Kq)) / (S.card : ℝ) := by
      intro j
      have hj_le_s : (j.val : ℝ) ≤ (s : ℝ) := by
        have := Nat.le_of_lt j.isLt
        exact_mod_cast this
      have hnum : Bprime * Kq + ((j.val : ℝ) * Kq) ≤
          Bprime * Kq + ((s : ℝ) * Kq) := by
        have := mul_le_mul_of_nonneg_right hj_le_s hKq_nonneg
        linarith
      exact div_le_div_of_nonneg_right hnum hSposR.le
    have hsum_le_card : ∑ j : Fin s, (Bprime * Kq + ((j.val : ℝ) * Kq)) /
        (S.card : ℝ) ≤ (s : ℝ) * ((Bprime * Kq + ((s : ℝ) * Kq)) /
          (S.card : ℝ)) := by
      calc ∑ j : Fin s, (Bprime * Kq + ((j.val : ℝ) * Kq)) / (S.card : ℝ)
          ≤ ∑ _j : Fin s, ((Bprime * Kq + ((s : ℝ) * Kq)) / (S.card : ℝ)) :=
            Finset.sum_le_sum (fun j _ => hterm j)
        _ = (s : ℝ) * ((Bprime * Kq + ((s : ℝ) * Kq)) / (S.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hconst_big : 32 * K5' + 32 < (3 / 4) * X ^ (aConst / 60) := by
      have hcp : 0 < CpConst := CpConst_pos
      have hcpp : 0 < C_pp := hCpp_pos
      have hK : 0 ≤ K5' := hK5'_nonneg
      have hlogm : 0 ≤ Real.log (2 * (m : ℝ)) := hlog2m_nonneg
      have hcpp300 : 0 < 300 * C_pp := by linarith
      have hge : 32 * K5' + 32 < (3 / 4) * hconstVal := by
        dsimp [hconstVal]
        nlinarith only [hcp, hcpp300, hK, hlogm]
      have hle := mul_le_mul_of_nonneg_left hconst_le (by norm_num : (0 : ℝ) ≤ 3 / 4)
      exact lt_of_lt_of_le hge hle
    have hs_nonnegR : 0 ≤ (s : ℝ) := by positivity
    have hsum_bound := selection_sum_bound (K5' := K5') (X := X) (A := (A : ℝ))
      (Q := Q) (s := (s : ℝ)) (S := (S.card : ℝ))
      hK5'_nonneg hX1 hAposR hQpos hScard_posR hs_nonnegR
      hA_le_X052 hX049_le_Q hs_high' hScard_lower hconst_big
    have hgamma : gammaCov = (1 / 4 : ℝ) := by unfold gammaCov; norm_num
    have hle : gammaCov + ∑ j : Fin s,
        (Bprime * Kq + ((j.val : ℝ) * Kq)) / (S.card : ℝ) < 1 / 4 + 3 / 4 := by
      rw [hgamma]
      have hlink : s * ((Bprime * Kq + (s * Kq)) / (S.card : ℝ)) < 3 / 4 := by
        simpa [Bprime, Kq, mul_assoc, mul_comm, mul_left_comm] using hsum_bound
      linarith only [hsum_le_card, hlink]
    have hle' := hle
    norm_num at hle'
    exact hle'
  -- selection
  have hs_draw_cond : X ^ betaIn * Real.log (2 * (M : ℝ)) ≤ (s : ℝ) := by
    have hlog2M_eq : Real.log (2 * (M : ℝ)) = Real.log 2 + Real.log (M : ℝ) := by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast hMpos.ne')]
    have hlog2_le : Real.log 2 ≤ X ^ (0.001 : ℝ) := by
      have hmem : Real.log 2 ≤ hconstVal := by
        dsimp [hconstVal]
        have hcp : 0 < CpConst := CpConst_pos
        have hcpp : 0 < C_pp := hCpp_pos
        have hK : 0 ≤ K5' := hK5'_nonneg
        have hlogm : 0 ≤ Real.log (2 * (m : ℝ)) := hlog2m_nonneg
        have hlog2lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        linarith
      have h2 := le_trans hmem hconst_le_0001
      have hexp : (0.0001 : ℝ) ≤ 0.001 := by norm_num
      exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
    have hlog2M_le : Real.log (2 * (M : ℝ)) ≤ X ^ (0.005 : ℝ) := by
      rw [hlog2M_eq]
      have hsum1 : Real.log 2 + Real.log (M : ℝ) ≤
          X ^ (0.001 : ℝ) + X ^ (0.004 : ℝ) := add_le_add hlog2_le hlogM_le_0004
      have hle1 : X ^ (0.001 : ℝ) ≤ X ^ (0.004 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hle2 : X ^ (0.001 : ℝ) + X ^ (0.004 : ℝ) ≤ 2 * X ^ (0.004 : ℝ) := by linarith
      have hle3 : 2 * X ^ (0.004 : ℝ) ≤ X ^ (0.005 : ℝ) := by
        have hpow : X ^ (0.004 : ℝ) * X ^ (aConst / 60) =
            X ^ (0.004 + aConst / 60 : ℝ) := by rw [Real.rpow_add hXpos]
        have hexp : (0.004 + aConst / 60 : ℝ) ≤ 0.005 := by unfold aConst; norm_num
        calc 2 * X ^ (0.004 : ℝ) = X ^ (0.004 : ℝ) * 2 := by ring
          _ ≤ X ^ (0.004 : ℝ) * X ^ (aConst / 60) :=
              mul_le_mul_of_nonneg_left h2_small3 (Real.rpow_pos_of_pos hXpos _).le
          _ = X ^ (0.004 + aConst / 60 : ℝ) := hpow
          _ ≤ X ^ (0.005 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hexp
      exact le_trans hsum1 (le_trans hle2 hle3)
    have hbeta : betaIn = (0.005 : ℝ) := by unfold betaIn; norm_num
    calc X ^ betaIn * Real.log (2 * (M : ℝ))
        ≤ X ^ (0.005 : ℝ) * X ^ (0.005 : ℝ) := by
          rw [hbeta]
          exact mul_le_mul_of_nonneg_left hlog2M_le (Real.rpow_pos_of_pos hXpos _).le
      _ = X ^ (0.01 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ (s : ℝ) := hs_low'
  let Dexpr : Subgroup (ZMod M)ˣ := Subgroup.closure ((fun p : ℕ =>
    if h : Nat.Coprime p M then ZMod.unitOfCoprime p h else 1) '' (S : Set ℕ))
  let Good : (Fin s → ↥S) → Prop := fun f =>
    ∀ g : Dexpr, ∃ T : Finset (Fin s),
      ∏ i ∈ T, G2b4.toUnitM M (f i).1 = (g : (ZMod M)ˣ)
  have hgoodcase : (1 - gammaCov) * (S.card : ℝ) ^ s ≤
      ((Finset.univ.filter (fun f : Fin s → ↥S => Good f)).card : ℝ) := by
    have hd := hdraw s hs_draw_cond
    simpa [Good, Dexpr, G2b4.toUnitM] using hd
  obtain ⟨f, hGoodF, hrowgood, hdistinct⟩ :=
    G2b4.exists_good_draws_from_new_modulus (setup := setup) (Q := Q)
      (hSpos := hSpos) (Good := Good) (g := gammaCov)
      (hg := by unfold gammaCov; norm_num)
      (hgood := hgoodcase) (Kq := Kq) (Bprime := Bprime)
      (hKq := hKq_nonneg) (hB := hBprime_nonneg)
      (hfiber := hfiber_S) (hsum := hsum) (hqmem := hqmem) (hrowbad := hrowbad)
  have hfinj : Function.Injective (fun j : Fin s => (f j).1) := by
    intro i j hij
    by_contra hne
    have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    have hfij : f i = f j := Subtype.ext hij
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact (hdistinct i j hlt) (by rw [hfij])
    · exact (hdistinct j i hgt) (by rw [hfij])
  have hDexpr_eq : Dexpr = G2b4.coverGroup M S := by
    dsimp [Dexpr]
    unfold G2b4.coverGroup G2b4.toUnitM
    rfl
  have hgood_bridge : ∀ g ∈ G2b4.coverGroup M S,
      ∃ T : Finset (Fin s), ∏ i ∈ T, G2b4.toUnitM M (f i).1 = g := by
    intro g hg
    have hgD : g ∈ Dexpr := by
      rw [hDexpr_eq]
      exact hg
    obtain ⟨T, hT⟩ := hGoodF ⟨g, hgD⟩
    refine ⟨T, ?_⟩
    simpa using hT
  exact WilliamsVariants.p211w_top_j9 X C_pp C rfl _ rfl hCpp_pos hCp_pos hC_ge_Cp K5 X5 K5' rfl m t hm hodd ht B g' hconstVal rfl hX2 P1 P2 F hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X P' A hApos Q Y qfun r1 r2 hP'props h2Q_lt hqrange qfunAll rfl hqAll_mem hqAll_pos U rfl p0 hp0prime hp0gtZ hp048 hp0m M rfl hMpos hMgt1 dU rfl hpdu Lf rfl Lp rfl hA_le_X052 hPlog_bound_X hlogLf_le_X hp0log_bridge h2_le_X01 Pdel rfl Fdel rfl hFdel_size hA_dvd_M S hSsub hDH hrel hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s rfl R rfl Lb rfl hs_high' hsRL_le_X3 Bfun hBsub hBcard hR_eq hsetup_Prime hsetup_Range hsetup_Card hsetup_Coll hsetup_Coprime hsetup_Disj setup rfl hSpos Dexpr rfl f hrowgood hfinj hgood_bridge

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
    ∀ (hX5 : X5 ≤ X),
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
    ∀ (hX049_le_Q : X ^ (0.49 : ℝ) ≤ Q),
    ∀ (h2Q_lt : 2 * Q < X / 2),
    ∀ (hqrange : ∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q),
    ∀ (hfiber : ∀ (q : ℕ), (↑(Finset.filter (fun (p : ℕ) => qfun p = q) (P')).card : ℝ) ≤ 2 * X / ((↑A : ℝ) * Q)),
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
    ∀ (h2_small3 : 2 ≤ X ^ (aConst / 60)),
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60)),
    ∀ (hAposR : 0 < (↑A : ℝ)),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    ∀ (Kq : ℝ),
    ∀ (hdef_Kq : Kq = (2 * X / ((↑A : ℝ) * Q) : ℝ)),
    ∀ (Bprime : ℝ),
    ∀ (hdef_Bprime : Bprime = (K5' * Q * X ^ (-(0.04 : ℝ)) : ℝ)),
    ∀ (Pdel : Finset ℕ),
    ∀ (hdef_Pdel : Pdel = ((Finset.filter (fun (p : ℕ) => p.Coprime M ∧ (qfun p).Coprime M) (P')) : Finset ℕ)),
    ∀ (Fdel : Finset ℕ),
    ∀ (hdef_Fdel : Fdel = ((Finset.filter (fun (f : ℕ) => f.Coprime M) (F)) : Finset ℕ)),
    ∀ (hKq_nonneg : 0 ≤ Kq),
    ∀ (hQleX : Q ≤ X),
    ∀ (hFdel_size : X ^ 7 / 2 ≤ (↑Fdel.card : ℝ)),
    ∀ (hA_dvd_M : A ∣ M),
    ∀ (S : Finset ℕ),
    ∀ (hSsub : S ⊆ Pdel),
    ∀ (hDH : Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)) ≤ Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1})),
    ∀ (hrel : (↑((Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ))).relIndex (Subgroup.comap (ZMod.unitsMap hA_dvd_M) (Subgroup.closure {-1}))) : ℝ) ≤ X ^ deltaIn),
    ∀ (hdraw : ∀ (s : ℕ), X ^ betaIn * Real.log (2 * (↑M : ℝ)) ≤ (↑s : ℝ) → (1 - gammaCov) * (↑S.card : ℝ) ^ s ≤ (↑(Finset.filter (fun (f : Fin s → ↥S) => ∀ (g : ↥(Subgroup.closure ((fun p => if h : p.Coprime M then ZMod.unitOfCoprime p h else 1) '' (↑S : Set ℕ)))), ∃ T, (∏ i ∈ T, if h : (↑(f i) : ℕ).Coprime M then ZMod.unitOfCoprime (↑(f i) : ℕ) h else 1) = (↑g : (ZMod M)ˣ)) Finset.univ).card : ℝ)),
    ∀ (hScard_lower : X ^ (1 - alphaIn) / (2 * (↑A : ℝ)) ≤ (↑S.card : ℝ)),
    ∀ (hScard_posR : 0 < (↑S.card : ℝ)),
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
    ∀ (hs_low' : X ^ (0.01 : ℝ) ≤ (↑s : ℝ)),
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
    ∀ (hBprime_nonneg : 0 ≤ Bprime),
    ∀ (hfiber_S : ∀ (q : ℕ), (↑(Finset.filter (fun (x : ↥S) => setup.qfun (↑x : ℕ) = q) Finset.univ).card : ℝ) ≤ Kq),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 hK5bound K5' hdef_K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hX5 P1 P2 F hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X P' A hApos Q Y qfun r1 r2 hP'props hX049_le_Q h2Q_lt hqrange hfiber qfunAll hdef_qfunAll hqAll_mem hqAll_pos U hdef_U p0 hp0prime hp0gtZ hp048 hp0m M hdef_M hMpos hMgt1 dU hdef_dU hpdu Lf hdef_Lf Lp hdef_Lp h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hAposR h2_le_X01 Kq hdef_Kq Bprime hdef_Bprime Pdel hdef_Pdel Fdel hdef_Fdel hKq_nonneg hQleX hFdel_size hA_dvd_M S hSsub hDH hrel hdraw hScard_lower hScard_posR hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s hdef_s R hdef_R Lb hdef_Lb hs_low' hs_high' hsRL_le_X3 Bfun hBsub hBcard hR_eq hsetup_Prime hsetup_Range hsetup_Card hsetup_Coll hsetup_Coprime hsetup_Disj setup hdef_setup hSpos hBprime_nonneg hfiber_S
  subst hdef_C
  subst hdef_K5'
  subst hdef_hconstVal
  subst hdef_qfunAll
  subst hdef_U
  subst hdef_M
  subst hdef_dU
  subst hdef_Lf
  subst hdef_Lp
  subst hdef_Kq
  subst hdef_Bprime
  subst hdef_Pdel
  subst hdef_Fdel
  subst hdef_s
  subst hdef_R
  subst hdef_Lb
  subst hdef_setup
  exact core_p211w_top_j8 X C_pp G hG hCpp_pos hCp_pos hC_ge_Cp K5 X5 hK5bound hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hX2 hX5 P1 P2 F hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X P' A hApos Q Y qfun r1 r2 hP'props hX049_le_Q h2Q_lt hqrange hfiber hqAll_mem hqAll_pos p0 hp0prime hp0gtZ hp048 hp0m hMpos hMgt1 hpdu h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hAposR h2_le_X01 hKq_nonneg hQleX hFdel_size hA_dvd_M S hSsub hDH hrel hdraw hScard_lower hScard_posR hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM hs_low' hs_high' hsRL_le_X3 Bfun hBsub hBcard hR_eq hsetup_Prime hsetup_Range hsetup_Card hsetup_Coll hsetup_Coprime hsetup_Disj hSpos hBprime_nonneg hfiber_S
