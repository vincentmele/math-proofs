# Which platform theorems the accepted proofs rest on

The platform keeps every accepted proof of a theorem, and an accepted proof may import other platform theorems, each of
which may have several accepted proofs. So "the closure" of a theorem is not unique: it depends on which accepted proof is
chosen at each node. This folder records one choice for the 48 roots of the mission (its 5 goals; its 37
milestones, 6 of them theorems proved for the author's earlier papers and 2 not in the paper; and the 6 supporting
theorems of the namespace that are not milestones), called tree B, and what every choice has in common. All data were
read from Prove2Me by GET requests on 27 December 2026, between 12:38 and 18:40 UTC, while the mission was private; a
proof accepted later could change them.

**Tree B** (132 theorems, 126 of them with a chosen accepted proof, and 21 definition bundles; every theorem Proved)
gives 37 of the 42 goals and milestones and 5 of the 6 supporting theorems an accepted proof whose whole tree
avoids the platform's formal proofs of the generalised and extended Riemann hypotheses
(`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`, `OAI.NumberTheory.ERH.extended_riemann_hypothesis`) and six
other platform theorems that state RH or GRH under other names (`mathlib_riemannHypothesis`,
`rh_zeta_zero_free_right_half`, `GRH.dirichlet_zero_free_bound`, `GRHLean.New.grh` and two
`TowardsGRH_*.dirichlet_zero_free_bound`). Those eight were found by name; every theorem of tree B whose name concerns
zeros of zeta or L-functions was reviewed by name and kind, not statement by statement, and none was found to state RH,
GRH or a zero-free region without a hypothesis. Tree B contains no `OAI.*` theorem, and so none of the platform's
formal proofs of a zero-free half-plane Re s > 7/8. Each node was taken from the text of its chosen accepted solution
(its import header), its published statement and every definition bundle it reaches; nothing was compiled here.

**In every choice**, the other six roots rest on formal proofs of GRH on the platform. With each candidate below
forbidden in turn, and every item not read counted as available, they are still left without a tree
(`unavoidable.txt`):

- The two milestones that are not in the paper, Theorems 1.4 and 1.3 with GRH from the platform
  (`GP2aLowerHalf.carmichael_lower_half_platform_grh`, `GP2aLowerHalf.carmichael_grh_alone_platform_grh`), import
  `GRH.dirichlet_zero_free_bound`, the platform's formal proof of GRH, by design.
- Lemma 2.8 (`ABCarmichael.lichtman_theorem_1_1`, Lichtman's Theorem 1.1), and through it Theorem 1.3
  (`GP2aLowerHalf.carmichael_grh_alone`, a goal), the step near a point of its proof
  (`GP2aLowerHalf.grh_alone_near_point`), Corollary 1.10(iii) (`GP2aLowerHalf.small_lambda_lower_grh`) and the
  milestone Theorem 1.3 with GRH from the platform, rest on the platform's formal proofs of the Riemann hypothesis
  (`mathlib_riemannHypothesis`) and of the generalised Riemann hypothesis
  (`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`), by other contributors, and on the platform's growth bound
  `OAI.TwoPointCorrelations.mrt_weak_hurwitz_growth` for the Hurwitz zeta function. The platform's proof of Lichtman's
  theorem goes through `HughesCSP.Paper.thm3_cramer` and `HughesCSP.HughesFinal.cramer`, whose only accepted proof
  imports `mathlib_riemannHypothesis` and, through `HughesCSP.KhaleGRH.hGRH_zf`,
  `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` (the `certificate_*.txt` files).

These proofs on the platform have not been refereed. Lichtman's Theorem 1.1 (arXiv:2211.09641) is unconditional; the
paper's own proofs of Theorem 1.3 and Corollary 1.10(iii) use, besides GRH as the stated hypothesis, only unconditional
results, Lichtman's theorem among them. No root needs the platform's formal proof of the extended Riemann hypothesis
or of a zero-free half-plane Re s > 7/8.

| File | What it is |
|---|---|
| `treeB.nodes.tsv` | every theorem of tree B: rank, name, id, status, visibility, statement author, the chosen accepted submission, its prover and date, and the theorems it imports; the six roots above appear with the submission `UNGROUNDED` (none in tree B) |
| `treeB.definitions.tsv` | every definition bundle of tree B, with id, author and SHA-256 |
| `treeB.per_root.txt` | for each of the 48 roots: whether tree B gives it a tree, and the size of its sub-tree |
| `treeB.summary.json` | totals: statuses, visibility, authors, imports outside Mathlib, and a scan of every chosen text, comments and strings stripped, for `native_decide`, `decide +native`, `Lean.ofReduceBool`, `axiom`, `sorry`, `implemented_by`, `extern`, `unsafe`, `skipKernelTC` (none found outside the statements' `sorry` placeholders) |
| `runB-treeB.log` | the search for tree B, ending in its verification with nothing assumed |
| `unavoidable.txt` | each candidate forbidden in turn, every item not read counted as available: the roots left without a tree |
| `certificate_lichtman_noGRHERH.txt`, `certificate_lichtman_noRHfamily.txt` | for Lemma 2.8, every route of accepted proofs, with the platform's proofs of GRH and ERH forbidden, and with the six theorems of the RH kind forbidden as well: each route ends in a forbidden theorem |
| `certificate_carmichael_grh_alone_noRHfamily.txt` | the same for Theorem 1.3, with all eight forbidden |
| `certificate_carmichael_lower_half_platform_grh_noRHfamily.txt` | the same for the milestone Theorem 1.4 with GRH from the platform |
