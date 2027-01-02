#!/usr/bin/env python3
"""Stage 5d: generates the headline proof files Head_<item>.lean.  Each is the text of the Prove2Me mission's statement file
(every-base/statements/Theorems/Thm_PomeranceWagstaffBases_<item>.lean) with (1) extra `import` lines after the statement file's
imports and (2) the line `  sorry` replaced by the proof below.  Everything else (namespace, `open ... in`, the statement) is byte for byte the statement file's;
check-copy-5cd.py verifies that."""
import os, sys
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # every-base/
K = os.path.join(R, 'statements', 'Theorems')
RES94 = 'LarsenShiftedCarmichael.lemma_9_4_residues'

HEADS = {
'residues_with_character': (['PWExist3', 'PWRes1', 'PWRes2', 'PWRes3', 'PWRes4'], '''
  intro a q α ha hq0 hq hαq hJ
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun hnot k u _ hu => PW5.residues_converse ha hq hnot k u hu⟩
  have h4q : 4 ∣ q := (Dvd.intro a rfl).trans hq
  by_cases hs : sqfPart a = 5 ∨ sqfPart a = 15
  · obtain ⟨k, hk, u, hu, hp⟩ :=
      PW5.residues_fwd_five LarsenShiftedCarmichael.lemma_9_4_residues ha hq0 hq hαq hJ hs h1 (h2 hs)
    have hkeq := PW5.k_of_prod hk h4q u (fun i => (hu i).1.2.1) hp
    subst hkeq
    exact ⟨u, hu, hp⟩
  · have h5 : ¬ ∃ c : ℕ, a = 5 * c ^ 2 := by
      rintro ⟨c, hc⟩
      exact hs (Or.inl (PW.sqfPart_eq_of PW.sf_five hc (by omega)))
    have h15 : ¬ ∃ c : ℕ, a = 15 * c ^ 2 := by
      rintro ⟨c, hc⟩
      exact hs (Or.inr (PW.sqfPart_eq_of PW.sf_fifteen hc (by omega)))
    have hAS : PW2a.AStruct a := PW2a.astruct_of_not (by omega) h5 h15
    have hαint : Int.gcd (α : ℤ) q = 1 := by rw [Int.gcd_natCast_natCast]; exact hαq
    have hχ : PW2a.chiA a q hq hq0 ((α : ℤ) : ZMod q) = 1 := by
      rw [Int.cast_natCast, PW2a.chiA_apply_nat hq hq0 hαq, hJ]; simp
    have hR1 : 3 ∣ q → ((α : ℤ) ≡ 1 [ZMOD 3] ↔ (α : ℤ) ≡ 1 [ZMOD 4]) := by
      intro h3
      have e3 : (α : ℤ) ≡ 1 [ZMOD 3] ↔ α ≡ 1 [MOD 3] := PW5.zmod_one_iff
      have e4 : (α : ℤ) ≡ 1 [ZMOD 4] ↔ α ≡ 1 [MOD 4] := PW5.zmod_one_iff
      rw [e3, e4]
      exact h1 h3
    exact PW5.kit_of_int hq hq0 (PW2a.lemma77_k LarsenShiftedCarmichael.lemma_9_4_residues hq hq0 hAS hαint hχ hR1)
'''),
'seeds_every_modulus': (['PWExist3'], '''
  intro m q₀ a₀ ℓ₀ hm hq hqe hg1 hg2 hl ε hε
  exact PW.prop74 m q₀ a₀ ℓ₀ hm hq hqe hg1 hg2 hl ε hε
'''),
'multipliers_with_character': (['PWExist3'], '''
  exact PW.lemma78
'''),
'odd_classes_count': (['PWExist3', 'PWAux2', 'PWOdd'], f'''
  intro a r m ha hm hg hH hG ε hε
  exact PW2a.theorem17_gen_of (PW2a.prop74Odd_of PW.prop74) (PW2a.lemma78Trivial_of PW.lemma78)
    {RES94} a r m ha hm hg hH hG ε hε
'''),
'even_classes_count': (['PWExist3', 'PWEven2', 'PWAll'], '''
  intro a r m ha hm hev hH hIII ε hε
  exact PW2a.thm18_gen PW.prop74 PW.lemma78 ha hm hev hIII ε hε
'''),
'counts_of_inputs': (['PWExist3', 'Head_odd_classes_count', 'Head_even_classes_count'], '''
  -- the four inputs are theorems here (stages 5b to 5d); the conclusion follows from `odd_classes_count` and `even_classes_count`
  exact ⟨fun a r m ha hm hg hH hG ε hε => odd_classes_count a r m ha hm hg hH hG ε hε,
    fun a r m ha hm hev hH hIII ε hε => even_classes_count a r m ha hm hev hH hIII ε hε⟩
'''),
'necessity': (['PWExist3', 'PWRes1', 'PWNec'], '''
  intro a r m n ha hm hnr hn
  obtain ⟨hH, hG⟩ := PW2a.necessity ha hm hnr hn
  show CondH a r m ∧ CondG a r m ∧ CondJacobi a r m
  refine ⟨hH, hG, fun hev => ?_⟩
  have hnev : Even n := by
    have h2 : 2 ∣ Nat.gcd n m := by rw [hnr.gcd_eq]; exact even_iff_two_dvd.mp hev
    exact even_iff_two_dvd.mpr (h2.trans (Nat.gcd_dvd_left n m))
  have hn0 : n ≠ 0 := by have := hn.1; omega
  refine ⟨n, by have := hn.1; omega, hnr, ?_⟩
  obtain ⟨hd, hcop⟩ := PW2a.cp_dvd_self (a := 2 * a) hn0
  exact PW5.jac_divisor_one ha hn hnev _ hd hcop
'''),
'stable_conditions': (['PWExist3'], '''
  intro a r m ha hm
  have hA := PWS.theoremA a r m ha hm
  exact ⟨hA.1, hA.2, fun hne => PWS.theoremA_odd a r m ha hm hne⟩
'''),
'bases_criterion': (['PWExist3'], '''
  intro a ha
  exact PW.theorem2 a ha
'''),
'characterization': (['PWExist3', 'PWAll'], f'''
  intro a r m ha hm
  have hA : (∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n) →
      ((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
        (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m)) := by
    rintro ⟨n, hnr, hn⟩
    obtain ⟨hH, hG⟩ := PW2a.necessity ha hm hnr hn
    exact ⟨fun _ => ⟨hH, hG⟩, fun hev => ⟨hH, (PW.lemmaN a r m ha hm hev ⟨n, hnr, hn⟩).2⟩⟩
  have hB : ((¬ Even (Nat.gcd r m) → CondH a r m ∧ CondG a r m) ∧
        (Even (Nat.gcd r m) → CondH a r m ∧ CondIIIstar a r m)) → CountForm a r m := by
    rintro ⟨h1, h2⟩
    by_cases hev : Even (Nat.gcd r m)
    · exact PW2a.count_of_target_gen PW.prop74 PW.lemma78 {RES94} ha hm (Or.inr ⟨hev, (h2 hev).2⟩)
    · exact PW2a.count_of_target_gen PW.prop74 PW.lemma78 {RES94} ha hm (Or.inl ⟨hev, (h1 hev).1, (h1 hev).2⟩)
  have hC : CountForm a r m → ∃ n : ℕ, n ≡ r [MOD m] ∧ IsPseudoprime a n := PW2a.exists_of_count
  exact ⟨⟨hA, fun h => hC (hB h)⟩, ⟨hB, fun h => hA (hC h)⟩⟩
'''),
'pw_conjecture_bases': (['PWExist3', 'PWAll'], f'''
  intro a ha
  refine ⟨fun hB r m hm hPW => ?_, fun hB => PW.printedFails a ha hB⟩
  exact PW2a.thm11a_gen PW.prop74 PW.lemma78 {RES94} ha hm hB hPW
'''),
'stable_form': (['PWExist3', 'PWAll'], f'''
  intro a r m ha hm
  have h := PW2a.stable_form_gen (r := r) PW.prop74 PW.lemma78 {RES94} ha hm
  have hA := PWS.theoremA a r m ha hm
  exact ⟨h.1, hA.1, hA.2.trans h.2.2⟩
'''),
}

def gen(name, extra, proof):
    stmt = open(os.path.join(K, f'Thm_PomeranceWagstaffBases_{name}.lean')).read()
    assert stmt.count('  sorry') == 1
    lines = stmt.split('\n')
    # imports of the statement file: leading lines starting with 'import '
    i = 0
    while lines[i].startswith('import '):
        i += 1
    head = lines[:i] + [f'import {m}' for m in extra] + lines[i:]
    out = '\n'.join(head).replace('  sorry', proof.strip('\n'))
    open(os.path.join(R, f'Head_{name}.lean'), 'w').write(out)

if __name__ == '__main__':
    only = sys.argv[1:]
    for name, (extra, proof) in HEADS.items():
        if only and name not in only:
            continue
        gen(name, extra, proof)
        print('wrote', name)
