-- Clean-room: written from the paper's mathematics only; the author's Lean (autoresearch@c4f129171efb) was not read.
import Mathlib
import Definitions.Def_ShuniaWilliams
import Definitions.Def_ShuniaAssembly
import Definitions.Def_ShuniaWilliams_G2b5_P20_TopSplit_1
import Theorems.Thm_WilliamsVariants_p211w_root
import Theorems.Thm_WilliamsVariants_p211w_top_j2

open ShuniaWilliams ShuniaWilliams.G2b5 ShuniaWilliams.G2b2 ShuniaWilliams.G2b4 in
open Classical in
set_option maxHeartbeats 4000000 in
theorem core_p211w_top_j1 :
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
    ∀ (Z0p : ℝ),
    ∀ (hprog : ∀ (Z : ℝ), Z0p ≤ Z → ∀ (L : ℕ), 2 ≤ L → ∀ (g : ℕ), g.Coprime L → ∃ p₀, Nat.Prime p₀ ∧ Z < (↑p₀ : ℝ) ∧ p₀ ≡ g [MOD L] ∧ Real.log (↑p₀ : ℝ) ≤ C_pp * Real.log ((↑L : ℝ) * Z)),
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
    ∀ (X0_Z0p : ℝ),
    ∀ (hX0_Z0p : ∀ (b : ℝ), X0_Z0p ≤ b → Z0p ≤ b ^ CpConst),
    ∀ (m t : ℕ),
    ∀ (hm : 1 < m),
    ∀ (hodd : Odd m),
    ∀ (ht : (t ^ 2 + 1) % m = 0),
    ∀ (B g' : ℕ),
    let hconstVal : ℝ := CpConst + 300 * C_pp + 64 * K5' + Real.log (2 * (↑m : ℝ)) + 1000;
    ∀ (hX2 : 2 ≤ X),
    ∀ (hXprop : X0_prop ≤ X),
    ∀ (hX5 : X5 ≤ X),
    ∀ (hXZ0p : X0_Z0p ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hP1sub : P1 ⊆ smoothFilter m t B 2 aConst X),
    ∀ (hP2sub : P2 ⊆ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hFcard : X ^ 7 ≤ (↑F.card : ℝ)),
    ∀ (hFlog : Real.log (↑(F.lcm (fun (f : ℕ) => f ^ 2 - 1) : ℕ) : ℝ) ≤ X ^ aConst),
    ∀ (hsignP : ∀ u ∈ P1 ∪ P2, ∀ v ∈ P1 ∪ P2, ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ 2 → ¬(ℓ ∣ u - 1 ∧ ℓ ∣ v + 1)),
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
    ∀ (hZ2 : 2 ≤ X ^ CpConst),
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (hlogX_Z : Real.log (X ^ CpConst) = CpConst * Real.log X),
    ∀ (hP1_mem : ∀ p ∈ P1, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst) ∧ 2 ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ aConst < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ X ^ bConst) ((p + 1).primeFactors)).card),
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (hcaseII : ∃ P' ⊆ P1, ∃ (A : ℕ), 0 < A ∧ ∃ (Q Y : ℝ) (qfun r1 r2 : ℕ → ℕ), X ^ (1 - gammaIn) / (↑A : ℝ) ≤ (↑P'.card : ℝ) ∧ (∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p) ∧ X ^ aConst < Y ∧ Y ≤ 2 * X ^ bConst ∧ X ^ ((1 - aConst) / 2) / 2 < Q ∧ X ^ (0.49 : ℝ) ≤ Q ∧ 2 * Q < X / 2 ∧ (∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q) ∧ (↑A : ℝ) * Q * Y * X ^ aConst ≤ 2 * (X + 1) ∧ ∀ (q : ℕ), (↑(Finset.filter (fun (p : ℕ) => qfun p = q) (P')).card : ℝ) ≤ 2 * X / ((↑A : ℝ) * Q)),
    G := by
  intro X C_pp C G hG hCpp_pos Z0p hprog hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound K5' hK5'_nonneg hK5_le_K5' X0_Z0p hX0_Z0p m t hm hodd ht B g' hconstVal hX2 hXprop hX5 hXZ0p P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hsignP hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hZ2 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem hcaseII
  subst hG
  obtain ⟨P', hP'subP1, A, hApos, Q, Y, qfun, r1, r2, hP'card, hP'props,
    hYgt, hYle, hVhalf_lt_Q, hX049_le_Q, h2Q_lt, hqrange, hprodeq, hfiber⟩ := hcaseII
  have hP'_base : ∀ p ∈ P', p.Prime ∧ X / 2 < (p : ℝ) ∧ (p : ℝ) ≤ X ∧
      p % 48 = 35 ∧ p % m = t % m ∧
      (∀ ℓ ∈ (p - 1).primeFactors, (ℓ : ℝ) ≤ X ^ aConst) := by
    intro p hp
    obtain ⟨hprime, hlow, hhigh, h48, hpm, hsmooth, _⟩ := hP1_mem p (hP'subP1 hp)
    exact ⟨hprime, hlow, hhigh, h48, hpm, hsmooth⟩
  have hP'ne : P'.Nonempty := by
    have hAposR : (0 : ℝ) < A := by exact_mod_cast hApos
    have hposR : 0 < X ^ (1 - gammaIn) / (A : ℝ) :=
      div_pos (Real.rpow_pos_of_pos hXpos _) hAposR
    have hcardR : 0 < (P'.card : ℝ) := lt_of_lt_of_le hposR hP'card
    have hcardN : 0 < P'.card := by exact_mod_cast hcardR
    exact Finset.card_pos.mp hcardN
  have hF_notP' : ∀ f ∈ F, f ∉ P' := by
    intro f hf hfp
    have hlowZ : X ^ CpConst / 2 < (f : ℝ) := (hP2_mem f (hFsubP2 hf)).2.1
    have hhighX : (f : ℝ) ≤ X := (hP1_mem f (hP'subP1 hfp)).2.2.1
    linarith [hZhalf_gt_X]
  let qfunAll : ℕ → ℕ := fun x => if x ∈ P' then qfun x else 1
  have hqAll_mem : ∀ p ∈ P', qfunAll p = qfun p := by
    intro p hp; simp [qfunAll, hp]
  have hqAll_not : ∀ x, x ∉ P' → qfunAll x = 1 := by
    intro x hx; simp [qfunAll, hx]
  have hqAll_pos : ∀ x, 0 < qfunAll x := by
    intro x
    by_cases hx : x ∈ P'
    · rw [hqAll_mem x hx]
      exact (hP'props x hx).1.pos
    · rw [hqAll_not x hx]; norm_num
  let N : ℕ := ⌊X⌋₊ + 1
  have hfloorX1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hNpos : 0 < N := by dsimp [N]; omega
  have hqAll_le_N : ∀ x, qfunAll x ≤ N := by
    intro x
    by_cases hx : x ∈ P'
    · rw [hqAll_mem x hx]
      have hqle2Q : (qfun x : ℝ) ≤ 2 * Q := (hqrange x hx).2
      have hqltX : (qfun x : ℝ) < X := by linarith
      have hfloor : qfun x ≤ ⌊X⌋₊ := Nat.le_floor hqltX.le
      dsimp [N]; omega
    · rw [hqAll_not x hx]; dsimp [N]; omega
  let U : Finset ℕ := F ∪ P'
  have hUne : U.Nonempty := by
    obtain ⟨p, hp⟩ := hP'ne
    exact ⟨p, Finset.mem_union_right F hp⟩
  have hU_mod24 : ∀ u ∈ U, u % 24 = 11 := by
    intro u hu
    rcases Finset.mem_union.mp hu with hF | hP
    · exact mod24_of_mod48_35 (hP2_mem u (hFsubP2 hF)).2.2.2.1
    · exact mod24_of_mod48_35 (hP'_base u hP).2.2.2.1
  have hU_modm : ∀ u ∈ U, u % m = t % m := by
    intro u hu
    rcases Finset.mem_union.mp hu with hF | hP
    · exact (hP2_mem u (hFsubP2 hF)).2.2.2.2.1
    · exact (hP'_base u hP).2.2.2.2.1
  have hU_sign : ∀ u ∈ U, ∀ v ∈ U, ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      ¬ (ℓ ∣ u - 1 ∧ ℓ ∣ v + 1) := by
    intro u hu v hv ℓ hℓ hℓ2 hbad
    apply hsignP u ?_ v ?_ ℓ hℓ hℓ2 hbad
    · rcases Finset.mem_union.mp hu with hF | hP
      · exact Finset.mem_union_right P1 (hFsubP2 hF)
      · exact Finset.mem_union_left P2 (hP'subP1 hP)
    · rcases Finset.mem_union.mp hv with hF | hP
      · exact Finset.mem_union_right P1 (hFsubP2 hF)
      · exact Finset.mem_union_left P2 (hP'subP1 hP)
  have hU_q : ∀ u ∈ U, qfunAll u = 1 ∨ ((qfunAll u).Prime ∧ 3 < qfunAll u ∧
      qfunAll u ∣ u + 1 ∧ ¬ (qfunAll u) ^ 2 ∣ u + 1) := by
    intro u hu
    rcases Finset.mem_union.mp hu with hF | hP
    · left; exact hqAll_not u (hF_notP' u hF)
    · right
      obtain ⟨hqp, hqdiv, hqV, hqnsq, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP'props u hP
      rw [hqAll_mem u hP]
      have h3q : 3 < qfun u := by
        have hR : (3 : ℝ) < (qfun u : ℝ) := lt_trans hV_gt3 hqV
        exact_mod_cast hR
      exact ⟨hqp, h3q, hqdiv, hqnsq⟩
  obtain ⟨p0, hp0prime, hp0gtZ, hp048, hp0m, hpdu_raw, hLdvd_raw, hdusq_raw,
    hp0log_raw⟩ :=
    WilliamsVariants.p211w_root (U := U) (q := qfunAll) (m := m) (t := t)
      hUne hU_mod24 hU_q hU_sign hm hodd ht hU_modm
      C_pp Z0p hCpp_pos hprog (X ^ CpConst) (hX0_Z0p X hXZ0p) hZ2
  have hp0gt2 : 2 < p0 := by
    have : (2 : ℝ) < (p0 : ℝ) := lt_of_le_of_lt hZ2 hp0gtZ
    exact_mod_cast this
  have hp0ge3 : 3 ≤ p0 := by omega
  have hp0sq_ge : 9 ≤ p0 ^ 2 := by nlinarith
  let M : ℕ := p0 ^ 2 - 1
  have hMpos : 0 < M := by dsimp [M]; omega
  have hMgt1 : 1 < M := by dsimp [M]; omega
  let dU : ℕ → ℕ := fun u => (u ^ 2 - 1) / qfunAll u
  let L : ℕ := U.lcm dU
  have hpdu : ∀ u ∈ U, p0 ≡ u [MOD dU u / 2] := by
    intro u hu
    have h := hpdu_raw u hu
    simpa [dU] using h
  have hdusq : ∀ u ∈ U, dU u ∣ p0 ^ 2 - 1 := by
    intro u hu
    have h := hdusq_raw u hu
    simpa [dU] using h
  have hp0logL : Real.log (p0 : ℝ) ≤
      C_pp * Real.log (((2 * m * L : ℕ) : ℝ) * X ^ CpConst) := by
    have h := hp0log_raw
    simpa [L, dU] using h
  let Lf : ℕ := F.lcm (fun f => f ^ 2 - 1)
  let Lp : ℕ := P'.lcm (fun p => (p ^ 2 - 1) / qfun p)
  have hF_lcm_eq : F.lcm dU = Lf := by
    dsimp [dU, Lf]
    apply Finset.lcm_congr rfl
    intro f hf
    simp [qfunAll, hF_notP' f hf]
  have hP_lcm_eq : P'.lcm dU = Lp := by
    dsimp [dU, Lp]
    apply Finset.lcm_congr rfl
    intro p hp
    simp [qfunAll, hp]
  have hL_decomp : L = Nat.lcm Lf Lp := by
    dsimp [L, U]
    rw [Finset.lcm_union, hF_lcm_eq, hP_lcm_eq]
    exact lcm_eq_nat_lcm _ _
  have hfF_ne : ∀ f ∈ F, f ^ 2 - 1 ≠ 0 := by
    intro f hf
    have hfp := (hP2_mem f (hFsubP2 hf)).1
    have h2 : 2 ≤ f := hfp.two_le
    have hsq : 4 ≤ f ^ 2 := by nlinarith
    omega
  have hpP_ne : ∀ p ∈ P', (p ^ 2 - 1) / qfun p ≠ 0 := by
    intro p hp
    have hpp := (hP'_base p hp).1
    have h2 : 2 ≤ p := hpp.two_le
    have hsq : 4 ≤ p ^ 2 := by nlinarith only [h2]
    obtain ⟨hqp, hqdiv, hqV, hqnsq, hqmax, hr1p, hr2p, hr12ne, hr1gt, hr1leXb,
      hr2gt, hr2leXb, hYhalf, hYr1le, hYr2le, hp1eq⟩ := hP'props p hp
    have hpge1 : 1 ≤ p := hpp.one_le
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      have h1 := Sign.mul_succ_pred_eq_sq_sub_one hpge1
      rw [mul_comm] at h1
      exact h1.symm
    have hmul : qfun p * ((p - 1) * A * r1 p * r2 p) = p ^ 2 - 1 := by
      rw [hfac, hp1eq]; ring
    have hquot : (p ^ 2 - 1) / qfun p = (p - 1) * A * r1 p * r2 p := by
      have hcancel := congrArg (fun x => x / qfun p) hmul
      rw [Nat.mul_div_cancel_left _ hqp.pos] at hcancel
      exact hcancel.symm
    rw [hquot]
    have hp1pos : 0 < p - 1 := by omega
    have hpos : 0 < (p - 1) * A * r1 p * r2 p := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1pos hApos) hr1p.pos) hr2p.pos
    exact hpos.ne'
  have hLf_pos : 0 < Lf := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro f hf; exact hfF_ne f hf
  have hLp_pos : 0 < Lp := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro p hp; exact hpP_ne p hp
  have hL_dvd_prod : L ∣ Lf * Lp := by
    rw [hL_decomp]
    exact lcm_dvd (dvd_mul_right Lf Lp) ⟨Lf, by ring⟩
  have hL_pos : 0 < L := by
    obtain ⟨c, hc⟩ := hL_dvd_prod
    have hprod_pos : 0 < Lf * Lp := mul_pos hLf_pos hLp_pos
    have hLc : L * c ≠ 0 := by rw [← hc]; exact hprod_pos.ne'
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hLc)
  -- constants and Y/A bounds
  have hconst_ge1000 : (1000 : ℝ) ≤ X ^ (aConst / 60) := by
    have hmem : (1000 : ℝ) ≤ hconstVal := by
      dsimp [hconstVal]
      have hcp : 0 < CpConst := CpConst_pos
      have hcpp : 0 < C_pp := hCpp_pos
      have hK : 0 ≤ K5' := hK5'_nonneg
      have hlogm : 0 ≤ Real.log (2 * (m : ℝ)) := by
        apply Real.log_nonneg
        have hm2 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
          nlinarith
        linarith
      nlinarith
    exact le_trans hmem hconst_le
  have h3_small : (3 : ℝ) ≤ X ^ (aConst / 60) := le_trans (by norm_num) hconst_ge1000
  have h2_small3 : (2 : ℝ) ≤ X ^ (aConst / 60) := le_trans (by norm_num) hconst_ge1000
  have hXa_ge1 : 1 ≤ X ^ aConst := by
    apply Real.one_le_rpow hX1; unfold aConst; norm_num
  have hYpos : 0 < Y := by
    have h1 : (1 : ℝ) < Y := lt_of_le_of_lt hXa_ge1 hYgt
    linarith
  have hY_ge1 : 1 ≤ Y := by
    have h1 : (1 : ℝ) < Y := lt_of_le_of_lt hXa_ge1 hYgt
    linarith
  exact WilliamsVariants.p211w_top_j2 X C_pp C rfl _ rfl hCpp_pos hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound K5' rfl hK5'_nonneg hK5_le_K5' m t hm hodd ht B g' hconstVal rfl hX2 hXprop hX5 P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem P' hP'subP1 A hApos Q Y qfun r1 r2 hP'card hP'props hYgt hYle hVhalf_lt_Q hX049_le_Q h2Q_lt hqrange hprodeq hfiber hP'_base hP'ne hF_notP' qfunAll rfl hqAll_mem hqAll_not hqAll_pos N rfl hNpos hqAll_le_N U rfl p0 hp0prime hp0gtZ hp048 hp0m M rfl hMpos hMgt1 dU rfl L rfl hpdu hdusq hp0logL Lf rfl Lp rfl hLf_pos hLp_pos hL_dvd_prod hL_pos hconst_ge1000 h2_small3 hXa_ge1 hYpos hY_ge1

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
    ∀ (Z0p : ℝ),
    ∀ (hprog : ∀ (Z : ℝ), Z0p ≤ Z → ∀ (L : ℕ), 2 ≤ L → ∀ (g : ℕ), g.Coprime L → ∃ p₀, Nat.Prime p₀ ∧ Z < (↑p₀ : ℝ) ∧ p₀ ≡ g [MOD L] ∧ Real.log (↑p₀ : ℝ) ≤ C_pp * Real.log ((↑L : ℝ) * Z)),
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
    ∀ (X0_Z0p : ℝ),
    ∀ (hX0_Z0p : ∀ (b : ℝ), X0_Z0p ≤ b → Z0p ≤ b ^ CpConst),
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
    ∀ (hXZ0p : X0_Z0p ≤ X),
    ∀ (P1 P2 F : Finset ℕ),
    ∀ (hP1sub : P1 ⊆ smoothFilter m t B 2 aConst X),
    ∀ (hP2sub : P2 ⊆ smoothFilter m t B KConst (aConst / (2 * CpConst)) (X ^ CpConst)),
    ∀ (hFsubP2 : F ⊆ P2),
    ∀ (hFcard : X ^ 7 ≤ (↑F.card : ℝ)),
    ∀ (hFlog : Real.log (↑(F.lcm (fun (f : ℕ) => f ^ 2 - 1) : ℕ) : ℝ) ≤ X ^ aConst),
    ∀ (hsignP : ∀ u ∈ P1 ∪ P2, ∀ v ∈ P1 ∪ P2, ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ 2 → ¬(ℓ ∣ u - 1 ∧ ℓ ∣ v + 1)),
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
    ∀ (hZ2 : 2 ≤ X ^ CpConst),
    ∀ (hXleZ : X ≤ X ^ CpConst),
    ∀ (hZhalf_gt_X : X < X ^ CpConst / 2),
    ∀ (hlogX_Z : Real.log (X ^ CpConst) = CpConst * Real.log X),
    ∀ (hP1_mem : ∀ p ∈ P1, Nat.Prime p ∧ X / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ aConst) ∧ 2 ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ aConst < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ X ^ bConst) ((p + 1).primeFactors)).card),
    ∀ (hP2_mem : ∀ p ∈ P2, Nat.Prime p ∧ X ^ CpConst / 2 < (↑p : ℝ) ∧ (↑p : ℝ) ≤ X ^ CpConst ∧ p % 48 = 35 ∧ p % m = t % m ∧ (∀ ℓ ∈ (p - 1).primeFactors, (↑ℓ : ℝ) ≤ X ^ (aConst / 2)) ∧ KConst ≤ (Finset.filter (fun (ℓ : ℕ) => X ^ (aConst / 2) < (↑ℓ : ℝ) ∧ (↑ℓ : ℝ) ≤ (X ^ CpConst) ^ ((10 : ℝ) ^ (-4 : ℤ))) ((p + 1).primeFactors)).card),
    ∀ (hcaseII : ∃ P' ⊆ P1, ∃ (A : ℕ), 0 < A ∧ ∃ (Q Y : ℝ) (qfun r1 r2 : ℕ → ℕ), X ^ (1 - gammaIn) / (↑A : ℝ) ≤ (↑P'.card : ℝ) ∧ (∀ p ∈ P', Nat.Prime (qfun p) ∧ qfun p ∣ p + 1 ∧ X ^ ((1 - aConst) / 2) < (↑(qfun p) : ℝ) ∧ ¬qfun p ^ 2 ∣ p + 1 ∧ (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ∣ p + 1 → ℓ ≤ qfun p) ∧ Nat.Prime (r1 p) ∧ Nat.Prime (r2 p) ∧ r1 p ≠ r2 p ∧ X ^ aConst < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ X ^ bConst ∧ X ^ aConst < (↑(r2 p) : ℝ) ∧ (↑(r2 p) : ℝ) ≤ X ^ bConst ∧ Y / 2 < (↑(r1 p) : ℝ) ∧ (↑(r1 p) : ℝ) ≤ Y ∧ (↑(r2 p) : ℝ) ≤ Y ∧ p + 1 = A * qfun p * r1 p * r2 p) ∧ X ^ aConst < Y ∧ Y ≤ 2 * X ^ bConst ∧ X ^ ((1 - aConst) / 2) / 2 < Q ∧ X ^ (0.49 : ℝ) ≤ Q ∧ 2 * Q < X / 2 ∧ (∀ p ∈ P', Q < (↑(qfun p) : ℝ) ∧ (↑(qfun p) : ℝ) ≤ 2 * Q) ∧ (↑A : ℝ) * Q * Y * X ^ aConst ≤ 2 * (X + 1) ∧ ∀ (q : ℕ), (↑(Finset.filter (fun (p : ℕ) => qfun p = q) (P')).card : ℝ) ≤ 2 * X / ((↑A : ℝ) * Q)),
    G := by
  intro X C_pp C hdef_C G hG hCpp_pos Z0p hprog hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound K5' hdef_K5' hK5'_nonneg hK5_le_K5' X0_Z0p hX0_Z0p m t hm hodd ht B g' hconstVal hdef_hconstVal hX2 hXprop hX5 hXZ0p P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hsignP hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hZ2 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem hcaseII
  subst hdef_C
  subst hdef_K5'
  subst hdef_hconstVal
  exact core_p211w_top_j1 X C_pp G hG hCpp_pos Z0p hprog hCp_pos hC_ge_Cp hC_coef_II X0_prop hprop41 K5 X5 hK5bound hK5'_nonneg hK5_le_K5' X0_Z0p hX0_Z0p m t hm hodd ht B g' hX2 hXprop hX5 hXZ0p P1 P2 F hP1sub hP2sub hFsubP2 hFcard hFlog hsignP hX16 hlog_small h12log2_small hconst_le hV_gt3 hmarginI hmarginDiff hmarginII hFmargin hs_low hs_high hl_low hl_high hR_high hX1 hXpos hlog_nonneg hlog_ge1 hZ2 hXleZ hZhalf_gt_X hlogX_Z hP1_mem hP2_mem hcaseII
