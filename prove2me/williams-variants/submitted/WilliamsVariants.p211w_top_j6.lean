-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_top_j7

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_j6 :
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
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60)),
    ∀ (hcond43 : √X * Real.log ((↑M : ℝ) * X) ≤ X ^ (1 - etaIn) / (↑A : ℝ)),
    ∀ (hAposR : 0 < (↑A : ℝ)),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    ∀ (hω_le061 : (↑M.primeFactors.card : ℝ) ≤ X ^ (0.61 : ℝ)),
    let Kq : ℝ := 2 * X / ((↑A : ℝ) * Q);
    let Bprime : ℝ := K5' * Q * X ^ (-(0.04 : ℝ));
    let Pdel : Finset ℕ := (Finset.filter (fun (p : ℕ) => p.Coprime M ∧ (qfun p).Coprime M) (P'));
    let Fdel : Finset ℕ := (Finset.filter (fun (f : ℕ) => f.Coprime M) (F));
    ∀ (hKq_nonneg : 0 ≤ Kq),
    ∀ (hQleX : Q ≤ X),
    ∀ (hdel : (↑M.primeFactors.card : ℝ) + (↑M.primeFactors.card : ℝ) * Kq ≤ X ^ (1 - gammaIn) / (↑A : ℝ) - X ^ (1 - alphaIn) / (↑A : ℝ)),
    G := by
  intro X C_pp C G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hX049_le_Q h2Q_lt hqrange hfiber hP'_base hP'ne hF_notP' qfunAll hqAll_mem hqAll_not hqAll_pos N hNpos hqAll_le_N U p0 hp0prime hp0gtZ hp048 hp0m M hMpos hMgt1 dU L hpdu hdusq Lf Lp hconst_ge1000 h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hcond43 hAposR h2_le_X01 hω_le061 Kq Bprime Pdel Fdel hKq_nonneg hQleX hdel
  subst hG
  have hPdel_size : X ^ (1 - alphaIn) / (A : ℝ) ≤ (Pdel.card : ℝ) := by
    have hprimeP' : ∀ p ∈ P', p.Prime := fun p hp => (hP'_base p hp).1
    have hqspecP : ∀ p ∈ P', qfun p = 1 ∨ (qfun p).Prime :=
      fun p hp => Or.inr (hP'props p hp).1
    have hfiber_split : ∀ r : ℕ,
        ((P'.filter (fun p => qfun p = r)).card : ℝ) ≤ Kq := by
      intro r; simpa [Kq] using hfiber r
    have hsurv := G2b4.surviving_deletion_size (P := P') (M := M) (q := qfun)
      (Kq := Kq) (A := X ^ (1 - gammaIn) / (A : ℝ))
      (B := X ^ (1 - alphaIn) / (A : ℝ))
      hprimeP' hMpos hqspecP hfiber_split hP'card hdel
    simpa [Pdel] using hsurv
  have hFdel_size : X ^ 7 / 2 ≤ (Fdel.card : ℝ) := by
    have hprimeF : ∀ f ∈ F, f.Prime := fun f hf => (hP2_mem f (hFsubP2 hf)).1
    have homega : (M.primeFactors.card : ℝ) ≤ X ^ 7 - X ^ 7 / 2 := by
      linarith [hω_le061, hFmargin]
    have hsurv := G2b4.surviving_coprime_size (F := F) (M := M)
      (A := X ^ 7) (B := X ^ 7 / 2) hMpos hprimeF hFcard homega
    simpa [Fdel] using hsurv
  -- A divides M
  have hA_dvd_M : A ∣ M := by
    obtain ⟨pstar, hpstar⟩ := hP'ne
    have hpstar_prime := (hP'_base pstar hpstar).1
    obtain ⟨hqp_s, hqdiv_s, hqV_s, hqnsq_s, hqmax_s, hr1p_s, hr2p_s, hr12_s,
      hr1gt_s, hr1leXb_s, hr2gt_s, hr2leXb_s, hYhalf_s, hYr1_s, hYr2_s,
      hp1eq_s⟩ := hP'props pstar hpstar
    have hpstar1 : 1 ≤ pstar := hpstar_prime.one_le
    have hfac : pstar ^ 2 - 1 = (pstar - 1) * (pstar + 1) := by
      have h1 := Sign.mul_succ_pred_eq_sq_sub_one hpstar1
      rw [mul_comm] at h1
      exact h1.symm
    have hdUstar : dU pstar = (pstar ^ 2 - 1) / qfun pstar := by
      simp [dU, hqAll_mem pstar hpstar]
    have hqpos := hqp_s.pos
    have hmul : qfun pstar * ((pstar - 1) * A * r1 pstar * r2 pstar) =
        pstar ^ 2 - 1 := by
      rw [hfac, hp1eq_s]; ring
    have hd_eq : dU pstar = (pstar - 1) * A * r1 pstar * r2 pstar := by
      rw [hdUstar]
      have hcancel := congrArg (fun x => x / qfun pstar) hmul
      rw [Nat.mul_div_cancel_left _ hqpos] at hcancel
      exact hcancel.symm
    have hAdivd : A ∣ dU pstar := by
      refine ⟨(pstar - 1) * r1 pstar * r2 pstar, ?_⟩
      rw [hd_eq]; ring
    have hdM : dU pstar ∣ M := by
      have := hdusq pstar (Finset.mem_union_right F hpstar)
      simpa [M] using this
    exact dvd_trans hAdivd hdM
  have hPdel_props : ∀ p ∈ Pdel, p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      Nat.Coprime p M ∧ p % A = A - 1 := by
    intro p hp
    obtain ⟨hpP', hcopPred⟩ := Finset.mem_filter.mp hp
    have hpb := hP'_base p hpP'
    obtain ⟨hqpp, hqdivp, hqVp, hqnsqp, hqmaxp, hr1pp, hr2pp, hr12p,
      hr1gtp, hr1lep, hr2gtp, hr2lep, hYhalfp, hYr1p, hYr2p, hp1eqp⟩ := hP'props p hpP'
    have hAdivp1 : A ∣ p + 1 := by
      refine ⟨qfun p * r1 p * r2 p, ?_⟩
      rw [hp1eqp]; ring
    exact ⟨hpb.1, hpb.2.1, hpb.2.2.1, hcopPred.1,
      mod_pred_of_dvd_succ hApos hAdivp1⟩
  have hpropRes := hprop41 X hXprop A M hApos hMgt1 hA_dvd_M hcond43
    Pdel hPdel_props (by simpa using hPdel_size)
  obtain ⟨S, hSsub, hSsize, hrest⟩ := hpropRes
  dsimp only at hrest
  obtain ⟨hDH, hrel, hchar, hdet, hdraw⟩ := hrest
  have hPdel_posR : 0 < (Pdel.card : ℝ) :=
    lt_of_lt_of_le (by
      have : 0 < X ^ (1 - alphaIn) / (A : ℝ) :=
        div_pos (Real.rpow_pos_of_pos hXpos _) hAposR
      exact this) hPdel_size
  have hScard_lower : X ^ (1 - alphaIn) / (2 * (A : ℝ)) ≤ (S.card : ℝ) := by
    have h1 : (Pdel.card : ℝ) / 2 ≤ (S.card : ℝ) := hSsize
    have h2 : X ^ (1 - alphaIn) / (A : ℝ) ≤ (Pdel.card : ℝ) := hPdel_size
    have hrew : X ^ (1 - alphaIn) / (2 * (A : ℝ)) =
        (X ^ (1 - alphaIn) / (A : ℝ)) / 2 := by
      field_simp [hAposR.ne']
    rw [hrew]
    linarith
  have hScard_posR : 0 < (S.card : ℝ) := by
    have hpos : (0 : ℝ) < X ^ (1 - alphaIn) / (2 * (A : ℝ)) :=
      div_pos (Real.rpow_pos_of_pos hXpos _) (by positivity)
    linarith
  have hSsubP1 : ∀ p ∈ S, p ∈ smoothFilter m t B 2 aConst X := by
    intro p hp
    have hpDel : p ∈ Pdel := hSsub hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp hpDel).1
    exact hP1sub (hP'subP1 hpP')
  have hFsub_bridge : ∀ f ∈ Fdel, f ∈ smoothFilter m t B KConst
      (aConst / (2 * CpConst)) (X ^ CpConst) := by
    intro f hf
    exact hP2sub (hFsubP2 (Finset.mem_filter.mp hf).1)
  have hSdel : ∀ p ∈ S, Nat.Coprime p M ∧ Nat.Coprime (qfunAll p) M := by
    intro p hp
    have hpDel : p ∈ Pdel := hSsub hp
    have hpPred := (Finset.mem_filter.mp hpDel).2
    have hpP' : p ∈ P' := (Finset.mem_filter.mp hpDel).1
    rw [hqAll_mem p hpP']
    exact hpPred
  have hFcopM : ∀ f ∈ Fdel, Nat.Coprime f M := fun f hf =>
    (Finset.mem_filter.mp hf).2
  have hFdvdM : ∀ f ∈ Fdel, (f ^ 2 - 1) ∣ M := by
    intro f hf
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    have h := hdusq f (Finset.mem_union_left P' hfF)
    have hq : qfunAll f = 1 := hqAll_not f (hF_notP' f hfF)
    have hd : dU f = f ^ 2 - 1 := by simp [dU, hq]
    rw [hd] at h
    simpa [M] using h
  have hp0Fmod : ∀ f ∈ Fdel, p0 ≡ f [MOD (f ^ 2 - 1) / 2] := by
    intro f hf
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    have hpdu' := hpdu f (Finset.mem_union_left P' hfF)
    have hq : qfunAll f = 1 := hqAll_not f (hF_notP' f hfF)
    have hd : dU f = f ^ 2 - 1 := by simp [dU, hq]
    rw [hd] at hpdu'
    exact hpdu'
  have hp0Smod : ∀ p ∈ S, p0 ≡ p [MOD (p ^ 2 - 1) / qfunAll p / 2] := by
    intro p hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp (hSsub hp)).1
    exact hpdu p (Finset.mem_union_right F hpP')
  have hp0PdvdM : ∀ p ∈ S, dU p ∣ M := by
    intro p hp
    have hpP' : p ∈ P' := (Finset.mem_filter.mp (hSsub hp)).1
    have := hdusq p (Finset.mem_union_right F hpP')
    simpa [M] using this
  -- blocks and RowSetup
  let s := sCaseII X
  let R := RCaseII X
  let Lb := LCaseII X
  have hs_low' : X ^ (0.01 : ℝ) ≤ (s : ℝ) := by simpa [s] using hs_low
  have hs_high' : (s : ℝ) ≤ 2 * X ^ (0.01 : ℝ) := by simpa [s] using hs_high
  have hR_high' : (R : ℝ) ≤ 2 * X ^ 2 := by simpa [R] using hR_high
  have hl_low' : X ^ (0.02 : ℝ) ≤ (Lb : ℝ) := by simpa [Lb] using hl_low
  have hl_high' : (Lb : ℝ) ≤ 2 * X ^ (0.02 : ℝ) := by simpa [Lb] using hl_high
  have hsRL_le_X3 : ((s * R * Lb : ℕ) : ℝ) ≤ X ^ 3 := by
    have hR2 : (R : ℝ) ≤ 2 * X ^ (2 : ℝ) := by
      have h2 : X ^ (2 : ℝ) = X ^ 2 := Real.rpow_natCast X 2
      rw [h2]; exact hR_high'
    have hsRL : (s : ℝ) * (R : ℝ) * (Lb : ℝ) ≤
        (2 * X ^ (0.01 : ℝ)) * (2 * X ^ (2 : ℝ)) * (2 * X ^ (0.02 : ℝ)) := by
      have hsR : (s : ℝ) * (R : ℝ) ≤
          (2 * X ^ (0.01 : ℝ)) * (2 * X ^ (2 : ℝ)) :=
        mul_le_mul hs_high' hR2 (by positivity) (by positivity)
      calc (s : ℝ) * (R : ℝ) * (Lb : ℝ)
          = ((s : ℝ) * (R : ℝ)) * (Lb : ℝ) := by ring
        _ ≤ ((2 * X ^ (0.01 : ℝ)) * (2 * X ^ (2 : ℝ))) * (2 * X ^ (0.02 : ℝ)) :=
            mul_le_mul hsR hl_high' (by positivity) (by positivity)
        _ = (2 * X ^ (0.01 : ℝ)) * (2 * X ^ (2 : ℝ)) * (2 * X ^ (0.02 : ℝ)) := by ring
    have hcombine : (2 * X ^ (0.01 : ℝ)) * (2 * X ^ (2 : ℝ)) * (2 * X ^ (0.02 : ℝ)) =
        8 * X ^ (2.03 : ℝ) := by
      have hpow1 : X ^ (0.01 : ℝ) * X ^ (2 : ℝ) = X ^ (0.01 + 2 : ℝ) := by
        rw [← Real.rpow_add hXpos]
      have hpow2 : X ^ (0.01 + 2 : ℝ) * X ^ (0.02 : ℝ) =
          X ^ ((0.01 + 2) + 0.02 : ℝ) := by rw [← Real.rpow_add hXpos]
      have hexp : (0.01 + 2) + (0.02 : ℝ) = 2.03 := by norm_num
      calc (2 * X ^ (0.01 : ℝ)) * (2 * X ^ (2 : ℝ)) * (2 * X ^ (0.02 : ℝ))
          = 8 * ((X ^ (0.01 : ℝ) * X ^ (2 : ℝ)) * X ^ (0.02 : ℝ)) := by ring
        _ = 8 * (X ^ (0.01 + 2 : ℝ) * X ^ (0.02 : ℝ)) := by rw [hpow1]
        _ = 8 * X ^ ((0.01 + 2) + 0.02 : ℝ) := by rw [hpow2]
        _ = 8 * X ^ (2.03 : ℝ) := by rw [hexp]
    have h8le : (8 : ℝ) ≤ X ^ (0.97 : ℝ) := by
      have h8 := le_trans (by norm_num : (8 : ℝ) ≤ 1000) hconst_ge1000
      have hexp : aConst / 60 ≤ (0.97 : ℝ) := by unfold aConst; norm_num
      exact le_trans h8 (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
    have hfinal : 8 * X ^ (2.03 : ℝ) ≤ X ^ 3 := by
      have hpow : X ^ (2.03 : ℝ) * X ^ (0.97 : ℝ) = X ^ 3 := by
        rw [← Real.rpow_add hXpos]
        have : (2.03 : ℝ) + 0.97 = 3 := by norm_num
        rw [this]
        exact Real.rpow_natCast X 3
      have h8le' : (8 : ℝ) ≤ X ^ (0.97 : ℝ) := h8le
      have hmul : X ^ (2.03 : ℝ) * 8 ≤ X ^ (2.03 : ℝ) * X ^ (0.97 : ℝ) :=
        mul_le_mul_of_nonneg_left h8le' (Real.rpow_pos_of_pos hXpos (2.03 : ℝ)).le
      calc 8 * X ^ (2.03 : ℝ) = X ^ (2.03 : ℝ) * 8 := by ring
        _ ≤ X ^ (2.03 : ℝ) * X ^ (0.97 : ℝ) := hmul
        _ = X ^ 3 := hpow
    have hcast : ((s * R * Lb : ℕ) : ℝ) = (s : ℝ) * (R : ℝ) * (Lb : ℝ) := by
      push_cast; ring
    rw [hcast]
    exact le_trans hsRL (le_trans (le_of_eq hcombine) hfinal)
  have hX3_le_X7half : X ^ 3 ≤ X ^ 7 / 2 := by
    have hX7eq : X ^ 7 = X ^ 3 * X ^ 4 := by
      rw [show 7 = 3 + 4 by norm_num, pow_add]
    have hX4 : (2 : ℝ) ≤ X ^ 4 := by
      have h := pow_le_pow_right₀ hX1 (by norm_num : (1 : ℕ) ≤ 4)
      have hXle : X ≤ X ^ 4 := by simpa using h
      linarith
    have hX3nn : 0 ≤ X ^ 3 := by positivity
    rw [hX7eq]
    calc X ^ 3 = X ^ 3 * 1 := by ring
      _ ≤ X ^ 3 * (X ^ 4 / 2) := by
          apply mul_le_mul_of_nonneg_left _ hX3nn
          linarith
      _ = X ^ 3 * X ^ 4 / 2 := by ring
  have hblocks_le_nat : s * R * Lb ≤ Fdel.card := by
    have hreal : ((s * R * Lb : ℕ) : ℝ) ≤ (Fdel.card : ℝ) :=
      le_trans hsRL_le_X3 (le_trans hX3_le_X7half hFdel_size)
    exact_mod_cast hreal
  obtain ⟨Bfun, hBsub, hBcard, hBdisj⟩ :=
    G2b3.exists_disjoint_blocks (F := Fdel) (s := s) (R := R) (L := Lb)
      hblocks_le_nat
  have hR_eq : R = ⌈X ^ 2⌉₊ := rfl
  -- history modulus bound
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log X := by
    have hNle : (N : ℝ) ≤ 2 * X := by
      have hfloor : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
      have : (1 : ℝ) ≤ X := hX1
      dsimp [N]; push_cast; linarith
    have hlogN' := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ)) hNle
    have h2X : Real.log (2 * X) = Real.log 2 + Real.log X := by
      rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog2le : Real.log 2 ≤ Real.log X := by
      have h2lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [hlog_ge1]
    rw [h2X] at hlogN'
    linarith
  exact WilliamsVariants.p211w_top_j7 X C_pp C rfl _ rfl hCpp_pos hCp_pos hC_ge_Cp K5 X5 hK5bound K5' rfl hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal rfl hX2 hX5 P1 P2 F hFsubP2 hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' A hApos Q Y qfun r1 r2 hP'props hX049_le_Q h2Q_lt hqrange hfiber qfunAll rfl hqAll_mem hqAll_not hqAll_pos N rfl hNpos hqAll_le_N U rfl p0 hp0prime hp0gtZ hp048 hp0m M rfl hMpos hMgt1 dU rfl hpdu Lf rfl Lp rfl hconst_ge1000 h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hAposR h2_le_X01 Kq rfl Bprime rfl Pdel rfl Fdel rfl hKq_nonneg hQleX hFdel_size hA_dvd_M S hSsub hDH hrel hdraw hScard_lower hScard_posR hSsubP1 hFsub_bridge hSdel hFcopM hFdvdM hp0Fmod hp0PdvdM s rfl R rfl Lb rfl hs_low' hs_high' hl_low' hsRL_le_X3 Bfun hBsub hBcard hBdisj hR_eq hlogN_le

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
    ∀ (hQpos : 0 < Q),
    ∀ (hA_le_X052 : (↑A : ℝ) ≤ X ^ (0.52 : ℝ)),
    ∀ (hconst_le_0001 : hconstVal ≤ X ^ (0.0001 : ℝ)),
    ∀ (hPlog_bound_X : Real.log (↑Lp : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlogLf_le_X : Real.log (↑Lf : ℝ) ≤ X ^ (0.001 : ℝ)),
    ∀ (hlog2m_nonneg : 0 ≤ Real.log (2 * (↑m : ℝ))),
    ∀ (hp0log_bridge : Real.log (↑p0 : ℝ) ≤ (C - CpConst - 1) * X ^ 3 * Real.log X),
    ∀ (hlogM_le_0004 : Real.log (↑M : ℝ) ≤ X ^ (0.004 : ℝ)),
    ∀ (hconst_big : 8 * (32 * C_pp + 1) ≤ X ^ (aConst / 60)),
    ∀ (hcond43 : √X * Real.log ((↑M : ℝ) * X) ≤ X ^ (1 - etaIn) / (↑A : ℝ)),
    ∀ (hAposR : 0 < (↑A : ℝ)),
    ∀ (h2_le_X01 : 2 ≤ X ^ (0.01 : ℝ)),
    ∀ (hω_le061 : (↑M.primeFactors.card : ℝ) ≤ X ^ (0.61 : ℝ)),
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
    ∀ (hdel : (↑M.primeFactors.card : ℝ) + (↑M.primeFactors.card : ℝ) * Kq ≤ X ^ (1 - gammaIn) / (↑A : ℝ) - X ^ (1 - alphaIn) / (↑A : ℝ)),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound K5' hdef_K5' hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hX049_le_Q h2Q_lt hqrange hfiber hP'_base hP'ne hF_notP' qfunAll hdef_qfunAll hqAll_mem hqAll_not hqAll_pos N hdef_N hNpos hqAll_le_N U hdef_U p0 hp0prime hp0gtZ hp048 hp0m M hdef_M hMpos hMgt1 dU hdef_dU L hdef_L hpdu hdusq Lf hdef_Lf Lp hdef_Lp hconst_ge1000 h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hcond43 hAposR h2_le_X01 hω_le061 Kq hdef_Kq Bprime hdef_Bprime Pdel hdef_Pdel Fdel hdef_Fdel hKq_nonneg hQleX hdel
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
  subst hdef_Kq
  subst hdef_Bprime
  subst hdef_Pdel
  subst hdef_Fdel
  exact core_p211w_top_j6 X C_pp G hG hCpp_pos hCp_pos hC_ge_Cp X0_prop hprop41 K5 X5 hK5bound hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hX16 hlog_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hX049_le_Q h2Q_lt hqrange hfiber hP'_base hP'ne hF_notP' hqAll_mem hqAll_not hqAll_pos hNpos hqAll_le_N p0 hp0prime hp0gtZ hp048 hp0m hMpos hMgt1 hpdu hdusq hconst_ge1000 h2_small3 hQpos hA_le_X052 hconst_le_0001 hPlog_bound_X hlogLf_le_X hlog2m_nonneg hp0log_bridge hlogM_le_0004 hconst_big hcond43 hAposR h2_le_X01 hω_le061 hKq_nonneg hQleX hdel
