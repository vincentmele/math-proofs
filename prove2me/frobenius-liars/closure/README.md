# Which platform theorems the accepted proofs rest on

The platform keeps every accepted proof of a theorem, and an accepted proof may import other platform theorems, each of
which may have several accepted proofs. So "the closure" of a theorem is not unique: it depends on which accepted proof is
chosen at each node. This folder records one choice for the 37 roots of the mission (its 2 goals, its 33 milestones for
the paper and its 2 reference milestones), called tree B, and what every choice has in common. All data were read from
Prove2Me by GET requests on 27 December 2026 (12:38 to 15:31 UTC); a proof accepted later could change them.

**Tree B** (4,007 theorems, 7,174 definition bundles, every theorem Proved) gives every root an accepted proof whose whole
tree avoids the platform's formal proofs of the generalised and extended Riemann hypotheses
(`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`, `OAI.NumberTheory.ERH.extended_riemann_hypothesis`) and six other
platform theorems that state RH or GRH under other names (`mathlib_riemannHypothesis`, `rh_zeta_zero_free_right_half`,
`GRH.dirichlet_zero_free_bound`, `GRHLean.New.grh` and two `TowardsGRH_*.dirichlet_zero_free_bound`). Those eight were
found by name; every theorem of tree B whose name concerns zeros of zeta or L-functions was reviewed by name and kind, not
statement by statement, and none was found to state RH or GRH. Each node was taken from the text of its chosen accepted solution (its import header), its published statement and
every definition bundle it reaches; nothing was compiled here.

**In every choice**, 15 of the roots rest on the platform's formal proofs of a zero-free half-plane Re s > 7/8:
`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` (ζ(s) ≠ 0), `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`
and `OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re`, all three in tree B, through the reference
milestone `TaoFivePrimes.mawia_reciprocal_sum_bound` (an explicit form of Mertens' formula for the sum of 1/p). The 15 are
that reference theorem and `thm_1_3_ii_asymptotic`, `cor_1_4_asymptotic`, `hr_eq_3_2`, `lemma_4_1_brun_progression`,
`lemma_4_8_rankin_lower`, `lemma_4_9_rankin_upper`, `lemma_4_10_chernoff`, `lemma_4_11_shifted_sieve_subsets`,
`lemma_5_2_bad_primes`, `prop_5_3_lower`, `cor_5_4_lower_half`, `sec6_step1_exceptional`, `sec6_step4_sifting_density` and
`thm_1_3_ii_upper_half`. With the three 7/8 statements forbidden as well, they have no accepted-proof tree at all, even
when every item not read is counted as available; the other 22 roots touch no `OAI.*` theorem. These proofs on the
platform have not been refereed. The paper's own proofs use no such result.

| File | What it is |
|---|---|
| `treeB.nodes.tsv` | every theorem of tree B: name, id, status, visibility, statement author, the chosen accepted submission, its prover and date, and the theorems it imports |
| `treeB.definitions.tsv` | every definition bundle of tree B, with id, author and SHA-256 |
| `treeB.per_root.txt` | for each root: the chosen submission and the size of its sub-tree; "watch-list hits" counts its `OAI.*` nodes |
| `treeB.summary.json` | totals: statuses, visibility, authors, imports outside Mathlib, and a scan of every chosen text for `native_decide`, `axiom`, `sorry`, `implemented_by`, `extern`, `unsafe` (none found outside the statements' `sorry` placeholders) |
| `run3-treeB.log` | the search for tree B, ending in its verification with nothing assumed: every root grounded |
| `run5-noRH-no78.log` | the same with the three 7/8 statements also forbidden: the 15 roots above are not grounded |
| `run4-noOAI.log` | the same with every `OAI.*` theorem forbidden: the same 15 are not grounded |
| `certificate_no78.txt`, `certificate_noRH_no78.txt` | for `TaoFivePrimes.mawia_reciprocal_sum_bound`, the full tree of failing routes with the 7/8 statements forbidden (with RH allowed, and with it forbidden): every accepted proof on every route ends in a 7/8 statement |
