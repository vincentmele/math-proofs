# math-proofs

Papers by Vincent Mele and the Lean formalisations of their results. The formal proofs were checked on
[Prove2Me](https://prove2.me). The results whose proofs do not use the platform's proof of the generalised Riemann
hypothesis are vendored here as ordinary Lean source, together with every Prove2Me theorem and definition they rest
on, and were compiled here with stock Lean. The one exception is 31 theorems of the mission of the paper on quadratic
Frobenius liars: their closure is about 6 GB, so it is vendored and built in the separate repository
[`vincentmele/math-proofs-vendored-closure`](https://github.com/vincentmele/math-proofs-vendored-closure), whose files `lean/closure-manifest/MANIFEST.tsv` lists with their SHA-256. Every
vendored file under `lean/vendor/` begins with a comment that names its Prove2Me item, its authors, its dates and its
licence; the 27 platform files that the tenth paper vendors, in `papers/2027-pseudoprimes-residue-classes/ancillary/lean/every-base/vendor-cheb/`,
are byte for byte the platform's texts, and `NOTICE` attributes them.

The papers are preprints (versions of 25, 26 and 31 December 2026 and 2 January 2027) and have not been peer reviewed; each gives its Zenodo DOI
on its first page. They and, where there are any, their Lean formalisations were written with Anthropic's Claude models, working as research
agents under the author's direction; the author set the questions and is responsible for the content. Each paper's own
disclosure is in `papers/*/AI-DISCLOSURE.md`.

## Index

Status and visibility as read on Prove2Me by GET requests on 2026-12-25. All five missions read **Proved** and
**public**, and every item and helper theorem listed under `prove2me/` reads public. Each Lean name in a paper's
`FORMAL.md` and each row of a `prove2me/<mission>/manifest.json` gives the theorem's id; its page is
`https://prove2.me/theorems/<id>`.
The mission of the sixth paper, *Odd composites without quadratic Frobenius liars of Jacobi symbol $-1$*, added on 2026-12-27, was read that day: it reads **Proved** and was
**private** when the paper was added; it is made public after the paper's release.
The mission of the seventh paper, *Carmichael numbers with $(\log x)^{\nu}$ prime factors: lower bounds under the generalised Riemann hypothesis, and an unconditional upper bound*, added on 2026-12-27, was read that day: it reads **Proved**
and was **private** when the paper was added; it is made public after the paper's release.
The eighth paper, *On the sharpness of the error term in Granville and Koukoulopoulos's extension of the LSD method: a correction*, added on 2026-12-31, is a correction note to Granville and Koukoulopoulos; it
has no Prove2Me mission and no Lean formalisation.
The mission of the ninth paper, *Larsen's method for $(\pm1,b)$-Carmichael numbers, Carmichael numbers in every compatible progression, and the exponent $1/108$*, added on 2026-12-31, was read that day: it reads
**Proved** and was **private** when the paper was added; it is made public after the paper's release.
The tenth paper, *Pseudoprimes in residue classes: the bases for which the conjecture of Pomerance and Wagstaff holds, and a form of it for every base*, added on 2027-01-02, has its Lean files in its own folder
[`papers/2027-pseudoprimes-residue-classes/ancillary/lean/`](papers/2027-pseudoprimes-residue-classes/ancillary/lean/), a Lake package that builds on `lean/vendor/`
(its README). Eight statements of its first formalisation form the Prove2Me mission `b8b202b6-323e-429e-9b9d-f869b2cf0faa`
(`PomeranceWagstaff`), which reads **Proved** and public; sixteen of its formal statements form the mission
`41bcf2e3-1e3b-488f-b05f-faf5d4f077f7` (`PomeranceWagstaffBases`), which was **private** when the paper was added; it is made public
once its proofs are accepted.

| Paper | Prove2Me mission | Status on Prove2Me | Groups of its theorem items |
|---|---|---|---|
| *On a question of Alford, Granville and Pomerance* ([`papers/2026-abcarmichael/`](papers/2026-abcarmichael/): [PDF](papers/2026-abcarmichael/paper.pdf), [TeX](papers/2026-abcarmichael/tex/manuscript.tex), [statement by statement](papers/2026-abcarmichael/FORMAL.md)) | `30385f4b-8518-4280-974e-7415bbab8a7e` ([`prove2me/abcarmichael/`](prove2me/abcarmichael/)); goal [`ABCarmichael.classification`](https://prove2.me/theorems/a874f61f-34a9-57b0-8e07-b555d572779a) | all 25 items Proved, the five goals included | 25 items: 10 GRH as hypothesis, 9 unconditional, 6 with the platform's GRH proof in their closure |
| *Carmichael numbers in short intervals and in residue classes under the generalised Riemann hypothesis* ([`papers/2026-carmichael-short-intervals/`](papers/2026-carmichael-short-intervals/): [PDF](papers/2026-carmichael-short-intervals/paper.pdf), [TeX](papers/2026-carmichael-short-intervals/tex/manuscript.tex), [statement by statement](papers/2026-carmichael-short-intervals/FORMAL.md)) | `188e5290-fddd-4507-a0bb-7525e73d8c52` ([`prove2me/carmichael-short/`](prove2me/carmichael-short/)); goal [`CarmichaelShort.short_intervals`](https://prove2.me/theorems/f518d8b2-7c68-5361-b5de-5b7366035350) | 19 of 20 items Proved, both goals included; display (4.1) Open and used by nothing | 20 items (2 of them items of the first mission): 6 GRH as hypothesis, 9 unconditional, 4 with the platform's GRH proof in their closure, 1 Open |
| *Carmichael numbers of order three and Agrawal's conjecture at $r=7$, under the generalised Riemann hypothesis and a smoothness hypothesis* ([`papers/2026-order-three/`](papers/2026-order-three/): [PDF](papers/2026-order-three/paper.pdf), [TeX](papers/2026-order-three/tex/manuscript.tex), [statement by statement](papers/2026-order-three/FORMAL.md)) | `53570d0b-622a-49b4-a8ea-d0f88e5e207d` ([`prove2me/higher-carmichael/`](prove2me/higher-carmichael/)); goal [`HigherCarmichael.agrawal_seven_count`](https://prove2.me/theorems/d2afebd1-f260-5b81-a289-77056f12df7d) | all 20 items Proved, the four goals included, through 19 helper theorems | 20 items: 10 GRH as hypothesis, 10 unconditional, none with the platform's GRH proof in its closure |
| *Variants of Williams numbers: order two, rigid Carmichael numbers and Frobenius congruences with Jacobi symbol $-1$* ([`papers/2026-williams-variants/`](papers/2026-williams-variants/): [PDF](papers/2026-williams-variants/paper.pdf), [TeX](papers/2026-williams-variants/tex/manuscript.tex), [statement by statement](papers/2026-williams-variants/FORMAL.md), [`ancillary/`](papers/2026-williams-variants/ancillary/)) | `13d3352c-b187-4882-a406-11cb86e9a00d` ([`prove2me/williams-variants/`](prove2me/williams-variants/)); goal [`WilliamsVariants.order_two_classification`](https://prove2.me/theorems/9d00d467-18c8-5b47-b587-f7a6684420bd) | all 20 items Proved, the four goals included, with all 26 of its helper theorems | 20 items: 13 unconditional, 7 with the platform's GRH proof in their closure; of the 26 helpers, 9 unconditional, 17 with the GRH proof ([`lean/WILLIAMS-VARIANTS-BUILD.md`](lean/WILLIAMS-VARIANTS-BUILD.md)) |
| *$(a,b)$-Carmichael numbers with a prescribed number of prime factors, under the generalised Riemann hypothesis* ([`papers/2026-prescribed-omega/`](papers/2026-prescribed-omega/): [PDF](papers/2026-prescribed-omega/paper.pdf), [TeX](papers/2026-prescribed-omega/tex/manuscript.tex), [statement by statement](papers/2026-prescribed-omega/FORMAL.md)) | `b6c50f1a-86a4-429c-8c5c-cc563437ce8e` ([`prove2me/abcarmichael-omega/`](prove2me/abcarmichael-omega/)); goal [`ABCarmichaelOmega.scale_count`](https://prove2.me/theorems/fded2fad-28aa-5d6d-a255-63b28fcdcb66) | 18 of 20 items Proved, the five goals included, with all 42 of its helper theorems; the two items quoting Alford, Grantham, Hayman and Shallue Open | 20 items: 12 GRH as hypothesis, 3 unconditional, 3 with the platform's GRH proof in their closure (`count_rad`, `conj2b_in_range`, `larsen_wright_theorem_1`), 2 Open; of the 42 helpers, 38 unconditional, 4 GRH as hypothesis ([`lean/ABCARMICHAEL-OMEGA-BUILD.md`](lean/ABCARMICHAEL-OMEGA-BUILD.md)) |
| *Odd composites without quadratic Frobenius liars of Jacobi symbol $-1$* ([`papers/2026-frobenius-liars/`](papers/2026-frobenius-liars/): [PDF](papers/2026-frobenius-liars/paper.pdf), [TeX](papers/2026-frobenius-liars/tex/manuscript.tex), [statement by statement](papers/2026-frobenius-liars/FORMAL.md), [`ancillary/`](papers/2026-frobenius-liars/ancillary/)) | `7562bf64-bbd4-403d-9c96-ddb5e8cb0536` ([`prove2me/frobenius-liars/`](prove2me/frobenius-liars/)); goals [`L2MinusVanishing.thm_1_2_mod12`](https://prove2.me/theorems/3be1f904-a8a4-5ff4-bb75-a12b4ca8915c) and [`L2MinusVanishing.thm_1_3_ii_asymptotic`](https://prove2.me/theorems/e17b8619-c000-563f-aa6d-9b5e76a4b811) | both goals and the 33 milestones of the paper's statements Proved, with all 65 helper theorems; of the 10 milestones kept from the paper's first version, 8 Proved and 2 Open (not used by the paper); read 2026-12-27, while the mission was private (it is made public after the paper's release) | 35 items (2 goals, 33 milestones), all unconditional as statements (none assumes RH, GRH or any other unproved hypothesis); a choice of accepted proofs (tree B, [`prove2me/frobenius-liars/closure/`](prove2me/frobenius-liars/closure/)) uses no platform proof of RH, GRH or ERH; in every choice, 14 of the items (Theorem 1.3(ii), which has four of them (the asymptotic formula, Steps 1 and 4 of Section 6 and the upper half), Corollary 1.4, Lemmas 4.1, 4.8–4.11 and 5.2, Proposition 5.3, Corollary 5.4 and Halberstam and Richert's (3.2)) rest, through `TaoFivePrimes.mawia_reciprocal_sum_bound`, on the platform's proofs, by other contributors and not refereed, that ζ(s) and certain Dirichlet and Hecke L-functions do not vanish for Re s > 7/8, as the platform stood on 27 December 2026; 77 of its 108 Proved theorems built with stock Lean in `lean/` ([`lean/FROBENIUS-LIARS-BUILD.md`](lean/FROBENIUS-LIARS-BUILD.md)), 21 of the paper's 35 statements among them; all 108, the 31 that rest on those proofs among them, built with their whole closure in a separate repository, [github.com/vincentmele/math-proofs-vendored-closure](https://github.com/vincentmele/math-proofs-vendored-closure); the accepted files are also under [`prove2me/frobenius-liars/`](prove2me/frobenius-liars/) |
| *Carmichael numbers with $(\log x)^{\nu}$ prime factors: lower bounds under the generalised Riemann hypothesis, and an unconditional upper bound* ([`papers/2026-carmichael-many-factors/`](papers/2026-carmichael-many-factors/): [PDF](papers/2026-carmichael-many-factors/paper.pdf), [TeX](papers/2026-carmichael-many-factors/tex/manuscript.tex), [statement by statement](papers/2026-carmichael-many-factors/FORMAL.md), [`ancillary/`](papers/2026-carmichael-many-factors/ancillary/)) | `2ab9b785-f68c-4693-8ebb-33a16141967d` ([`prove2me/carmichael-many-factors/`](prove2me/carmichael-many-factors/)); goals [`GP2aLowerHalf.carmichael_grh_alone`](https://prove2.me/theorems/a4a68acb-b4c7-5bf7-82c5-2f95b1c9b72b), [`…carmichael_lower_half`](https://prove2.me/theorems/180bc7fc-0804-54ba-bc74-1169de3b73ce), [`…carmichael_hierarchy`](https://prove2.me/theorems/4bdef3b5-19be-5daa-8468-0afcd9173a48), [`…carmichael_below_half`](https://prove2.me/theorems/fa574581-3ae1-512e-b3c4-e62681fcb456) and [`…carmichael_upper_bound`](https://prove2.me/theorems/3cf7118f-53e0-5c51-87a1-34bb5b20cd75) | all 5 goals and all 37 milestones Proved (35 for the paper's statements, 6 of them theorems proved for the author's earlier papers, and 2 not in the paper), with its 56 other theorems (6 proof steps and 50 helper theorems), all Proved; read 2026-12-27, while the mission was private (it is made public after the paper's release) | 40 items for the paper (5 goals and 35 milestones) and 2 milestones not in the paper; statements that assume GRH take it as a hypothesis; the 2 milestones not in the paper use the platform's proof of GRH; in every choice of accepted proofs, the proofs of Lemma 2.8 and, through it, of Theorem 1.3 with its step near a point (Section 8.3) and Corollary 1.10(iii) rest on the platform's proofs of RH and GRH, by other contributors and not refereed, as the platform stood on 27 December 2026; a choice of accepted proofs for the other 37 goals and milestones (tree B, [`prove2me/carmichael-many-factors/closure/`](prove2me/carmichael-many-factors/closure/)) uses no platform proof of RH, GRH or ERH; 85 of its 92 theorems built with stock Lean in `lean/` ([`lean/CARMICHAEL-MANY-FACTORS-BUILD.md`](lean/CARMICHAEL-MANY-FACTORS-BUILD.md)), Lemmas 2.1, 2.2, 2.3(i), 2.4 and 2.5 built there already; Lemma 2.8, Theorem 1.3 with its step near a point (Section 8.3), Corollary 1.10(iii) and the two milestones not in the paper, with two more helper theorems of their proofs, verified on Prove2Me only; all the accepted files are under [`prove2me/carmichael-many-factors/`](prove2me/carmichael-many-factors/) |
| *On the sharpness of the error term in Granville and Koukoulopoulos's extension of the LSD method: a correction* ([`papers/2026-gk-correction/`](papers/2026-gk-correction/): [PDF](papers/2026-gk-correction/paper.pdf), [TeX](papers/2026-gk-correction/tex/manuscript.tex), [`ancillary/`](papers/2026-gk-correction/ancillary/)) | none: a correction note, not formalised | — | no theorem items; the numerical checks of its Section 6 are the PARI/GP script `checks.gp` and its log `checks.log` in [`ancillary/`](papers/2026-gk-correction/ancillary/) |
| *Larsen's method for $(\pm1,b)$-Carmichael numbers, Carmichael numbers in every compatible progression, and the exponent $1/108$* ([`papers/2026-larsen-method/`](papers/2026-larsen-method/): [PDF](papers/2026-larsen-method/paper.pdf), [TeX](papers/2026-larsen-method/tex/manuscript.tex), [statement by statement](papers/2026-larsen-method/FORMAL.md), [`ancillary/`](papers/2026-larsen-method/ancillary/)) | `b288e535-cea8-409d-83de-eaedfe5dfb53` ([`prove2me/larsen-method/`](prove2me/larsen-method/)); goals [`LarsenShiftedCarmichael.thm_ab_compat`](https://prove2.me/theorems/f26945f0-ad18-500c-a4c7-08e507b13065), [`…thm_every_odd_b`](https://prove2.me/theorems/cc1db2f1-a162-5660-b961-9933599e5dd1), [`…cor_every_b`](https://prove2.me/theorems/1d95a077-c575-5c7c-b040-0f671949140d), [`…thm_1_7`](https://prove2.me/theorems/e403ee1b-6151-5805-9a7b-eecd061ece7f) and [`…thm_1_8`](https://prove2.me/theorems/b30a6259-47e1-5d8d-bdb7-77b2ef1f2a10) | all 5 goals and all 84 milestones Proved, with all 269 helper theorems; read 2026-12-31, while the mission was private (it is made public after the paper's release) | 89 items (5 goals and 84 milestones), all unconditional as statements (none assumes RH or GRH; some are implications, such as the deductions from Proposition 4.1, itself a proved milestone, and the statements of the conditional route of Appendix B, which assume its Hypothesis 5.3); the accepted proofs of all 358 theorems, with the 280 platform theorems they rest on, use no platform proof of RH, GRH or ERH, none of the platform's proofs that ζ(s) and Dirichlet and Hecke L-functions do not vanish for Re s > 7/8, and not `TaoFivePrimes.mawia_reciprocal_sum_bound`; all 358 built with stock Lean in `lean/` ([`lean/LARSEN-METHOD-BUILD.md`](lean/LARSEN-METHOD-BUILD.md)); the accepted files are also under [`prove2me/larsen-method/`](prove2me/larsen-method/) |
| *Pseudoprimes in residue classes: the bases for which the conjecture of Pomerance and Wagstaff holds, and a form of it for every base* ([`papers/2027-pseudoprimes-residue-classes/`](papers/2027-pseudoprimes-residue-classes/): [PDF](papers/2027-pseudoprimes-residue-classes/paper.pdf), [TeX](papers/2027-pseudoprimes-residue-classes/tex/manuscript.tex), [`ancillary/`](papers/2027-pseudoprimes-residue-classes/ancillary/), [Lean](papers/2027-pseudoprimes-residue-classes/ancillary/lean/)) | [`b8b202b6-323e-429e-9b9d-f869b2cf0faa`](https://prove2.me/missions/b8b202b6-323e-429e-9b9d-f869b2cf0faa) (`PomeranceWagstaff`: eight statements of the paper's first formalisation) and, for the existence results, `41bcf2e3-1e3b-488f-b05f-faf5d4f077f7` (`PomeranceWagstaffBases`: the sixteen statements of [`ancillary/lean/every-base/statements/`](papers/2027-pseudoprimes-residue-classes/ancillary/lean/every-base/statements/)) | `PomeranceWagstaff`: **Proved** and public (read 2027-01-02); `PomeranceWagstaffBases`: **private** when the paper was added (2027-01-02), made public once its proofs are accepted | the paper's Lean is a Lake package of its own ([`ancillary/lean/`](papers/2027-pseudoprimes-residue-classes/ancillary/lean/), its README): the elementary results on Mathlib alone, the existence results for every base on the platform theorems of `lean/vendor/` and on the platform theorem on Frobenius elements with its closure, vendored there (NOTICE), all accepted by the platform's verifier and not refereed; every `#print axioms` shows only the three standard axioms |

The groups:

- **GRH as hypothesis.** The published statement assumes GRH: `ABCarmichael.GRHStatement`, or the platform's
  equivalent `NearCubicPrimality.DirichletGRH`. No proof in its closure uses the platform's proof of GRH.
- **Unconditional.** The statement assumes no GRH, and no proof in its closure uses the platform's proof of GRH.
- **Platform GRH proof.** The closure of every accepted proof contains
  `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`, the platform's formal proof of GRH. That development has
  about 3.86 million lines and is **not** included here, and it has not been refereed. These items get the Prove2Me
  shortcut only: the accepted files under `prove2me/`, with ids. In the first paper all six pass through
  `ACarmichael.supply_every_alpha`, which uses Hughes's Theorem 3 (`HughesCSP.Paper.thm3_cramer`). In the second,
  Lemma 1.6 (`supply_lichtman`), Theorem 1.1 (`short_intervals`, which uses Lemma 1.6) and Corollary 1.3
  (`least_in_class_lichtman`) pass through the first paper's display (6.2), `ABCarmichael.lichtman_theorem_1_1`,
  whose platform proof also uses Hughes's Theorem 3. No item of the order-three mission is in this group. Of the
  Williams-variants mission, seven items are. Five (`carmichael_qtwo_count`, `rigid_free_pool_assembly`,
  `rigid_consequences` and the goals `rigid_order_two_count` and `frobenius_inert_count`) are, through Shunia's
  public theorems (`ShuniaWilliams.assembly_inputs_in`, then `ShuniaWilliams.prime_in_progression_uniform`); the
  other two (`williams_root_class_23_count` and `williams_not_order_two_count`) are through the helper
  `p211w_root_assembly`, then `p211w_root_inputs` and `p211w_top_head`, whose proof imports
  `ShuniaWilliams.prime_in_progression_uniform`. So are 17 of its 26 helpers: those three, and 14 through the
  definition bundles `ShuniaWilliams_G2b5_*`, which import `ShuniaWilliams.smooth_predecessor_in`: `p211w_case_one`,
  `p211w_case_two`, `p211w_root`, `p211w_top_i1`, `p211w_top_i2` and `p211w_top_j1` to `p211w_top_j9`. These count
  theorems carry no GRH hypothesis because they import public platform theorems that rest on the platform's proof
  of GRH; the paper states its counts as implications from named hypotheses. Of the
  ABCarmichaelOmega mission, three items are: the goal `count_rad` and the milestone `conj2b_in_range`, through the
  first paper's `ABCarmichael.published_supply` (and so `ACarmichael.supply_every_alpha`), and the cited
  `larsen_wright_theorem_1`, whose one accepted proof imports the GRH theorem itself. None of its 42 helpers is.
- **Open.** No accepted proof on Prove2Me.

The first two groups are the **self-standing** set: 19 items of the first paper, 14 of the second, all 20 of the
order-three mission, 22 of the Williams-variants mission (13 items and 9 helper theorems) and 57 of the
ABCarmichaelOmega mission (15 items and 42 helper theorems), 77 of the mission of the paper on quadratic Frobenius liars (`7562bf64`, namespace `L2MinusVanishing`) (24 items and 53 helper theorems) and
85 of the mission of the paper on Carmichael numbers with many prime factors (`2ab9b785`, namespace `GP2aLowerHalf`) (32 items and 53 helper theorems) and
358 of the mission of the paper on Larsen's method (`b288e535`, namespace `LarsenShiftedCarmichael`) (89 items and 269 helper theorems), **652 in all** (`ABCarmichael.grh_prime_sum` belongs to
the first two missions). The helpers of these missions are listed as items so that each is compiled and checked
even when no self-standing item imports it (five Williams-variants helpers are imported by no self-standing item,
and two ABCarmichaelOmega helpers, `p217c_upper_exponent` and `p217c_omega_upper`, are imported only by
`conj2b_in_range`, which is not built). Every goal of the order-three
mission assumes GRH (`ABCarmichael.GRHStatement`) and a smoothness hypothesis that nobody can prove, so a goal there
is a proved implication. The groups were computed by two least-fixpoint derivations over every accepted Prove2Me
proof: one with all of them, one with the GRH theorem forbidden (`tools/export_closure.py` and `tools/classify.py`;
results in `tools/results/classification.json`). One theorem of another mission that the first paper cites,
`ACarmichael.count_one_minus_o1`, contains the platform's GRH proof.

The sixth paper's mission (`L2MinusVanishing`): its 35 items for the paper (2 goals and 33 milestones) are unconditional as statements (none assumes RH, GRH or any other unproved hypothesis). A choice of accepted proofs for them, tree B (`prove2me/frobenius-liars/closure/`: 4,007 theorems and 7,174 definition bundles, read by GET on 2026-12-27), uses neither the platform's proof of GRH or ERH nor six other theorems that state RH or GRH under other names. In every choice, 14 of the items (Theorem 1.3(ii), which has four of them (the asymptotic formula, Steps 1 and 4 of Section 6 and the upper half), Corollary 1.4, Lemmas 4.1, 4.8–4.11 and 5.2, Proposition 5.3, Corollary 5.4 and Halberstam and Richert's (3.2)) rest, through `TaoFivePrimes.mawia_reciprocal_sum_bound` (an explicit form of Mertens' formula (2.15) of Iwaniec and Kowalski), on the platform's proofs, by other contributors, that ζ(s) and certain Dirichlet and Hecke L-functions do not vanish for Re s > 7/8 (`OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re`, `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`, `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`), as the platform stood on 27 December 2026; those proofs have not been refereed. The paper's own proofs use no such result. The mission's Lean is built with stock Lean in two places: `lean/` of this repository has 77 of its 108 Proved theorems (24 items, 21 of them statements of the paper, and 53 helper theorems), with every platform theorem and definition bundle they rest on (`lean/FROBENIUS-LIARS-BUILD.md`); a separate repository, https://github.com/vincentmele/math-proofs-vendored-closure, holds the whole closure of all 108 and builds them, the other 31, which rest on `TaoFivePrimes.mawia_reciprocal_sum_bound` and through it on those proofs, among them (commit `6f1bdf9`; `lean/closure-manifest/MANIFEST.tsv` lists its files). The accepted files are also under `prove2me/frobenius-liars/`.

The seventh paper's mission (`GP2aLowerHalf`): its statements that assume GRH take it as a hypothesis (`ABCarmichael.GRHStatement`), and two milestones that are not in the paper discharge it with the platform's proof of GRH (`GRH.dirichlet_zero_free_bound`), which has not been refereed. In every choice of accepted proofs, as the platform stood on 27 December 2026, the platform's proof of Lemma 2.8 (Lichtman's theorem, `ABCarmichael.lichtman_theorem_1_1`), and through it the proofs of Theorem 1.3 with its step near a point (Section 8.3), Corollary 1.10(iii) and the milestone Theorem 1.3 with GRH from the platform, rest on the platform's proofs, by other contributors, of the Riemann hypothesis and of GRH (`mathlib_riemannHypothesis`, `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`, through `HughesCSP.HughesFinal.cramer`); those proofs have not been refereed. The paper's own proofs of Theorem 1.3 and Corollary 1.10(iii) use, besides GRH as the stated hypothesis, only unconditional results, Lichtman's theorem among them. A choice of accepted proofs for the other 37 goals and milestones, tree B (`prove2me/carmichael-many-factors/closure/`: 126 theorems with a chosen accepted proof and 21 definition bundles, read by GET on 2026-12-27), uses neither the platform's proofs of GRH or ERH nor six other theorems that state RH or GRH under other names, nor any `OAI.*` theorem. Of the mission's 92 theorems, 85 (32 of its 36 items and 53 of its 56 helper theorems) are vendored and built with stock Lean in `lean/` (`lean/CARMICHAEL-MANY-FACTORS-BUILD.md`), with every platform theorem and definition bundle they rest on; Lemmas 2.1, 2.2, 2.3(i), 2.4 and 2.5, theorems of the author's earlier papers, were built there already. Lemma 2.8, Theorem 1.3 with its step near a point (Section 8.3), Corollary 1.10(iii) and the two milestones not in the paper, and two more helper theorems of their proofs, are verified on Prove2Me only. All the accepted files are also under `prove2me/carmichael-many-factors/`.

The ninth paper's mission (`LarsenShiftedCarmichael`): its 89 items (5 goals and 84 milestones) and 269 helper theorems are unconditional as statements: none assumes RH or GRH; some are implications, such as the deductions from Proposition 4.1 (itself a proved milestone) and the statements of the conditional route of the paper's Appendix B, which assume its Hypothesis 5.3. Their accepted proofs, with the platform theorems outside the mission on which they rest (638 theorems, 358 of the mission and 280 platform theorems outside it, each with the accepted proof chosen in `tools/results/derivation_release.json`), use no platform proof of RH, GRH or ERH, none of the platform's proofs that ζ(s) and Dirichlet and Hecke L-functions do not vanish for Re s > 7/8, and not `TaoFivePrimes.mawia_reciprocal_sum_bound`. All 358 theorems of the mission (89 items and 269 helper theorems) are vendored and built with stock Lean in `lean/` (`lean/LARSEN-METHOD-BUILD.md`), with every platform theorem and definition bundle they rest on. The accepted files are also under `prove2me/larsen-method/`.

## Layout

```
papers/<paper>/        tex/manuscript.tex, paper.pdf (both unedited copies; see SOURCE-COMMIT), AI-DISCLOSURE.md
                       (the paper's own disclosure section, verbatim), FORMAL.md (statement -> Lean name -> path);
                       papers/2026-williams-variants/ancillary/: the PARI/GP script of the paper's numerical checks
                       papers/2026-frobenius-liars/ancillary/: the paper's script of checks and its census programs
                       papers/2026-carmichael-many-factors/ancillary/: the paper's script of checks and its two counting programs
                       papers/2026-gk-correction/ancillary/: the PARI/GP script of the note's numerical checks and its log
                       (papers/2026-gk-correction/ has no FORMAL.md: the note is not formalised)
                       papers/2026-larsen-method/ancillary/: the paper's script of checks, its census and verification
                       programs and the reviews' re-checks, with their logs
                       papers/2027-pseudoprimes-residue-classes/ancillary/: the Go and PARI/GP programs of the paper's checks
                       with their logs, and lean/: the paper's Lean files, a Lake package of its own that
                       builds on lean/vendor/ and on the platform files it vendors (every-base/vendor-cheb/)
                       (papers/2027-pseudoprimes-residue-classes/ has no FORMAL.md: its ancillary/lean/README.md says what is where)
lean/                  Lake project: Lean v4.33.1, Mathlib 0df444a, autoImplicit off
  MathProofs/<Ns>/     one module per self-standing item: imports its vendored statement module
  Statements/          Mathlib-only statements of every mission item (definitions inlined, bodies `sorry`)
  Check.lean           imports every self-standing item and runs `#print axioms` on it
  CHECK-OUTPUT.txt     the `#print axioms` output of Check.lean from the last build
  WILLIAMS-VARIANTS-BUILD.md  each item and helper of the Williams-variants mission: built or not, and why
  ABCARMICHAEL-OMEGA-BUILD.md each item and helper of the ABCarmichaelOmega mission: built or not, and why
  FROBENIUS-LIARS-BUILD.md    each item and helper of the mission on quadratic Frobenius liars: where it is built
  CARMICHAEL-MANY-FACTORS-BUILD.md  the same for the mission on Carmichael numbers with many prime factors
  LARSEN-METHOD-BUILD.md      the same for the mission on Larsen's method
  closure-manifest/   the files of the separate closure repository, with SHA-256 and its commit
  vendor/              the generated Prove2Me closure of the self-standing items (see below)
prove2me/<mission>/    submitted/ (accepted solution files, byte for byte), statements/, definitions/,
                       manifest.json (ids, verdicts, dates, authors, group), README.md
tools/                 exporter, generator, checks, classification, layout, copy_paper.sh, verify_prove2me.py
  inputs/              the mission items and the roots of the export
  results/             derivations, classification, structure and licence checks, GET re-reads
```

## The vendored closure (`lean/vendor/`)

The 652 self-standing items rest on **970 Prove2Me theorems and 336 definition bundles**: 2,277 Lean modules,
410,482 lines with their attribution headers (solutions 326,803; definition bundles 47,798; statement modules 35,863). Per mission,
the items alone need (modules and lines counted with the headers): the first paper 142 theorems and 47 bundles (332 modules, 77,972 lines); the second 88 theorems and 54 bundles (231 modules, 43,895 lines); the order-three mission 69 theorems and 23 bundles (162 modules, 31,120 lines), among them its 19 helper theorems `HigherCarmichael.p210*`; the Williams-variants mission 25 theorems and 6 bundles (57 modules, 10,738 lines); the ABCarmichaelOmega mission 158 theorems and 24 bundles (341 modules, 70,855 lines); the mission of the paper on quadratic Frobenius liars (`7562bf64`, namespace `L2MinusVanishing`) 130 theorems and 39 bundles (300 modules,
63,816 lines); the mission of the paper on Carmichael numbers with many prime factors (`2ab9b785`, namespace `GP2aLowerHalf`) 129 theorems and 21 bundles (280 modules, 43,100 lines); the mission of the paper on Larsen's method (`b288e535`, namespace `LarsenShiftedCarmichael`) 638 theorems and 319 bundles (1,596 modules, 325,304 lines). Every proof choice of 2026-12-25 is unchanged. Each theorem of the closure takes one accepted proof, chosen by a well-founded
derivation: a theorem's proof may use only theorems derived before it. The derivation is in
`tools/results/derivation_release.json`, and every vendored item's ids and authors are in
`lean/vendor/provenance.json` and `NOTICE`.

For each theorem `X`, `tools/generate_lake.py` writes two modules, each beginning with an attribution header (added
on 2026-12-27): a comment, placed before the file's first line, that names the Prove2Me item with its id and link,
the author and date of the statement, the accepted submission used with its author and dates, the licence
(Apache-2.0 under Prove2Me's terms, or "not confirmed; see NOTICE" for content dated before 2026-09-24 15:55 UTC)
and the file's mechanical edits. Definition bundles get the same header; `lean/vendor/CHANGES-FROM-PROVE2ME.md`
documents it.

- `vendor/Theorems/Thm_X.lean` is the platform's own module for `X`: the published preamble and `formal_statement`,
  byte for byte, with two import lines added and the single `sorry` replaced by `p2m_close @P2MRelease.sol_X`. The
  tactic `p2m_close` (`vendor/P2MRelease/Close.lean`, meta code) reverts the hypotheses and closes the goal with
  `exact`.
- `vendor/Proofs/Sol_X.lean` is the accepted solution with mechanical edits only: `theorem solution` is renamed
  `P2MRelease.sol_X` (two solutions also declare a helper `theorem solution` inside a namespace of their own; only
  the root one is renamed); every other top-level named declaration (`alias` included) is made `private`; and where a
  solution names `solution` again later, a `#print axioms solution` is pointed at the new name and an
  `export <namespace> (solution)` line is turned into a comment.

Definition bundles are copied verbatim after their header, except for one documented change (the author's decisions
of 2026-12-23 and 2026-12-27).
Seven pairs of vendored modules declared the same public name, and Lean refuses to import two modules that do. In all
seven pairs the two declarations have the same statement:

1. `Definitions.Def_SWPort_000` inlines its own copy of the platform theorem
   `AnalyticOn.norm_le_of_norm_le_on_sphere`, which `Theorems.Thm_AnalyticOn_norm_le_of_norm_le_on_sphere` also
   declares.
2. `Definitions.Def_TGRZ_TG17b_Zeta3` and `Definitions.Def_V2T8_S1Lemma` both declare
   `TernaryGoldbach.MinorArcs.{zeta_three_halves_eq, zeta_three_halves_nonneg, rpow_three_halves}`. The bundle
   `V2T33_TIIDefs2` imports both, so this pair may already clash on Prove2Me itself.
3. `Definitions.Def_TPB_PrimeNumberTheoremAnd_ZetaBounds` and
   `Definitions.Def_HughesCSP_LeanLabBV_PNTPort_StrongPNT_ZetaBounds` both declare the lemma `Finset.Ioc_eq_Ico`
   (2026-12-30, with the mission of the paper on Larsen's method (`b288e535`, namespace `LarsenShiftedCarmichael`)). The two lemmas have the same type, which Lean accepts twice on import, but their
   auxiliary matchers are definitions, which it does not. The two bundles meet in
   `Proofs.Sol_LarsenShiftedCarmichael_prop_5_5` and in `Check.lean`. The copy in the TPB bundle is the one
   renamed, as it has fewer dependants.
4. (pairs 4 to 7) The bundles `TPB_PrimeNumberTheoremAnd_{EulerMaclaurin, Rectangle, ResidueCalcOnRectangles,
   ZetaBounds}` and `Zeta23_FromPNTPlus_{EulerMaclaurin, Rectangle, ResidueCalcOnRectangles, ZetaBounds}` (two
   ports of the same PrimeNumberTheoremAnd files) define, with the same text, `B1`, `RectangleBorder`, `HIntegral`,
   `HolomorphicOn`, `RectangleBorderIntegrable`, `RectangleIntegral`, `RectangleIntegral'`, `VIntegral`,
   `riemannZeta0` and `ζ₀'` (2026-12-30). Only `Check.lean` imports both sides (the TPB side through four items of
   the mission on Larsen's method, the other through 64 earlier items). The TPB copies are renamed: on that side
   the renames reach only TPB bundles, whereas on the other the `ResidueCalcOnRectangles` names reach a published
   statement.

`tools/generate_lake.py` renames the bundle's copy with a `_vendored_<module>` suffix, together with every reference
to it in a module that sees that bundle. That is 15 names and 202 occurrences, in 10 bundles: `SWPort_000`,
`SWPort_001`, `TGRZ_TG17b_Zeta3` and seven `TPB_PrimeNumberTheoremAnd_*` bundles (`EulerMaclaurin`, `MediumPNT`,
`MediumPNT_Part2`, `Rectangle`, `ResidueCalcOnRectangles`, `ZetaBounds`, `ZetaBounds_Part2`).
`lean/vendor/CHANGES-FROM-PROVE2ME.md` lists every change. No published statement and no accepted solution is
touched by these renames. The other duplicate names that `tools/check_structure.py` lists (26 in 5 pairs of
modules) break no build: they are theorems of the same type, which Lean accepts on import, or copies inside a
namespace that the check's textual reading takes for root names.

The separate closure repository [`vincentmele/math-proofs-vendored-closure`](https://github.com/vincentmele/math-proofs-vendored-closure) holds the whole closure of the 108 Proved theorems of the mission of the paper on quadratic Frobenius liars (`7562bf64`, namespace `L2MinusVanishing`), the 8 platform
theorems their proofs import and the three platform theorems on Re s > 7/8, as one Lake project. Its `BUILD.md`
records the build (`lake build Check`, stock Lean v4.33.1, Mathlib `0df444a`, 0 errors) and its `CHECK-OUTPUT.txt`
the `#print axioms` of those 119 theorems, each on `propext`, `Classical.choice` and `Quot.sound` only. There a
statement module imports its proof, so names meet that never meet on Prove2Me; the repository renames them with the
suffix `_vendored_<module>` and lists every rename in its `CHANGES-FROM-PROVE2ME.md`; no published statement is
changed. Of its 4,021 vendored statements, 4,018 are byte-identical to the platform's text; the other three (`TaoFivePrimes.rosser_schoenfeld_theta_lower_finite_large_{low,mid,high}`) differ only in line endings (the platform text has CR LF). `lean/FROBENIUS-LIARS-BUILD.md` says, item by item, where each theorem of the mission is built.

## What "verified by Prove2Me" means here

Prove2Me compiles each submitted solution against the published statement, with the theorems it imports given as
statements. A theorem reads **Proved** once it has an accepted proof whose imported theorems are all Proved. The
platform runs Lean v4.33.1 with Mathlib `0df444a`. This repository takes those verdicts as its evidence; the local
build below repeats the compile of the self-standing part with stock Lean.

- `tools/verify_prove2me.py` re-reads the verdicts by GET requests. On 2026-12-25 all 251 items and helpers listed in
  the five `manifest.json` files read as recorded, every one public
  (`tools/results/verify_prove2me_2026-12-25.json`). On 2026-12-23 the 100 files in the `submitted/` directories of
  the first two missions were also compared with the accepted solutions on the platform, and all were
  byte-identical (`tools/results/verify_prove2me_2026-12-23.json`).
- All 245 files in the `submitted/` directories of the first five missions are byte-identical to the solution texts
  of the export by GET from which `lean/vendor/` was generated (`tools/check_release.py`).
- The missions of the sixth and seventh papers were read by GET on 2026-12-27, while they were private
  (`prove2me/frobenius-liars/`, `prove2me/carmichael-many-factors/`); the theorems of both that are vendored here
  have their published statements byte for byte (`tools/results/structure_check.json`). The outside theorems they
  import were vendored already, with the same accepted proofs, apart from `ArtinPrimitiveRoots.mertens_product`,
  added with the sixth paper's mission; the closures of the others that the sixth paper's built items import (53
  theorems, 34 bundles) were read again by GET on 2026-12-27 (`tools/verify_vendored.py`) and are unchanged.
- The mission of the ninth paper was read by GET on 2026-12-31, while it was private (`prove2me/larsen-method/`):
  its 358 theorems are vendored here with the same accepted proofs as in its `manifest.json`
  (`lean/vendor/provenance.json`) and with their published statements byte for byte
  (`tools/results/structure_check.json`); the 638 theorems of its closure were read again by GET on 2026-12-31
  (`tools/verify_vendored.py`) and are unchanged (`lean/LARSEN-METHOD-BUILD.md`).

## What is built

**Everything under `lean/` was compiled** with stock Lean v4.33.1 (`leanprover/lean4:v4.33.1`, Release build, commit
`819816b2`), Mathlib `0df444a` and `autoImplicit` off, as on Prove2Me: on 2026-12-27 the 209 items of the first six
missions from an empty build directory, then the 85 of the seventh incrementally on that build; from 2026-12-29
to 2026-12-31 the 358 of the ninth paper's mission (the eighth paper has no Lean), incrementally on that build, in
four steps as the mission grew; the 132 items of the first five had also been built from an empty build directory
on 2026-12-25. Mathlib came prebuilt from a workspace pinned to the same commit; nothing in it was rebuilt.

| Build | Modules compiled | Result | Wall time | Peak memory |
|---|---|---|---|---|
| 2026-12-27, from an empty build directory: `lake build Check Statements` | 851 vendored, 209 item modules, `Check`, the six `Statements/*.lean` files | 0 errors | 30 min 46 s (6 cores, `LEAN_NUM_THREADS=6`) | 9.1 GB, the peak of the build's memory scope (12 GB cap) |
| 2026-12-27, incrementally on that build, with the mission of the paper on Carmichael numbers with many prime factors (`2ab9b785`, namespace `GP2aLowerHalf`): the same command | 259 (172 vendored, 85 item modules, `Check`, `Statements/GP2aLowerHalf.lean`) | 0 errors | 11 min 18 s (6 cores, `LEAN_NUM_THREADS=6`) | 11.9 GB, the peak of the build's memory scope (12 GB cap) |
| 2026-12-29, incrementally on that build, with the 27 theorems of the mission of the paper on Larsen's method (`b288e535`, namespace `LarsenShiftedCarmichael`) then Proved: the same command | 83 (1,078 vendored and 321 item modules in all, `Check`, the eight `Statements/*.lean` files) | 0 errors | 9 min 45 s (1 core, `LEAN_NUM_THREADS=1`) | 7.6 GB for the largest single `lean` process, 8.6 GB summed over the `lean` and `lake` processes (sampled throughout) |
| 2026-12-30, incrementally on that build, with all 289 Proved theorems of that mission: the same command | 1,318, then, after the renames of pairs 3 to 7, 27 and 30, and `Check` (2,136 vendored and 583 item modules in all) | 0 errors (two earlier runs stopped at the duplicate names that the renames remove) | 36 min 30 s (25 min on 4 cores, then 11 min 30 s on 6), then 2 min 22 s and 2 min 37 s on 6, and 14 s for `Check` | 5.7 GB, the peak of the build's memory scope (6.4 GB, at its cap, in the rebuild after the renames) |
| 2026-12-30, incrementally on that build, with the 37 theorems of the mission's first two extensions (326 in all): the same command | 30, then 81 (2,212 vendored and 620 item modules in all) | 0 errors | 2 min 17 s, then 4 min 4 s (2 cores) | 6.1 GB, the peak of the build's memory scope (6 GB cap) |
| 2026-12-31, incrementally on that build, with the 32 theorems of its third extension (358 in all): the same command | 99 (2,277 vendored and 652 item modules in all) | 0 errors | 15 min 33 s (2 cores) | 6.4 GB, the peak of the build's memory scope, which is its 6 GiB cap (no kill) |
| 2026-12-25, from an empty build directory: `lake build Check Statements` | 692 vendored, 132 item modules, `Check`, the five `Statements/*.lean` files | 0 errors | 23 min 38 s (held to 6 cores with `taskset`) | 21.1 GB `memory.peak` of the build's cgroup, page cache included |

- **Axioms.** `Check.lean` runs `#print axioms` on each of the 652 self-standing items. Every one depends on `propext`, `Classical.choice` and `Quot.sound` only: no `sorryAx` and no other axiom (19 of the first paper, 14 of the second, 20 of the order-three mission, 22 of the Williams-variants mission, 57 of the ABCarmichaelOmega mission, 77 of the sixth paper's mission, 85 of the seventh's, 358 of the ninth's). The output is in
  `lean/CHECK-OUTPUT.txt`, whose header gives the total and the builds.
- **Warnings.** The build gives linter warnings (unused variables and tactics, deprecations) and the 691
  "declaration uses `sorry`" warnings of the eight `lean/Statements/*.lean` files (25, 20, 20, 29, 62, 90, 88 and 357), which state the
  mission items and prove nothing. No vendored module uses `sorry`.
- **Slowest modules.** In the build of 2026-12-25, the definition bundles `V2T5b_SmallFsq` (819 s) and `V2T5b2_SmallFsq` (775 s), then `Proofs.Sol_ABCarmichaelOmega_p212e_final` and `Proofs.Sol_ABCarmichaelOmega_p217a_final` (299 s each). In the incremental builds of the ninth paper's mission,
  the solution of the platform theorem `NumberField.exists_completedDedekindZeta_package` (139 s, on 4 shared
  cores, 2026-12-30) and, of the mission, `Proofs.Sol_LarsenShiftedCarmichael_ab_witness` (300 s),
  `p246b_ab1_resid` (205 s) and `p246b_ab1_extend` (164 s), on 2 cores (2026-12-31).
- No vendored proof needed a change to compile, the 162 self-standing theorems added on 2026-12-27 (and the platform
  theorem `ArtinPrimitiveRoots.mertens_product`, which they import) and the 358 of the ninth paper's mission included
  (that mission needed the renames of pairs 3 to 7 above, in definition bundles of other contributors). Some accepted proofs raise
  `maxHeartbeats`, as published. Adding them needed one fix of `tools/export_closure.py` (theorems that only
  definition bundles import are walked even when their records are cached), and `tools/release_layout.py` leaves
  out of a mission's statements file the helpers whose published statements import other theorems' modules (they
  cannot be stated with Mathlib alone; they are built and checked like the others).

Four generator fixes were needed, each a mechanical edit described above:
- the renames of the duplicate-name pairs (the first two made before building; five more on 2026-12-30, after
  builds stopped at them);
- `private` on the `alias` declarations of solutions (three aliases were each declared by two or three solutions);
- the `solution` references after the renamed theorem;
- only the root `theorem solution` renamed when a solution also declares a namespaced one.

The structural checks (`tools/results/structure_check.json`, `tools/results/release_check.json`) also pass:

| Check | Result |
|---|---|
| every import resolves (to a vendored module, Lean core, or a package pinned by Mathlib `0df444a`) | pass: 0 unresolved |
| import graph acyclic | pass |
| each `Thm_X` module equals the published preamble + statement byte for byte (after removing the attribution header and undoing the two documented edits) | pass: 970 of 970 |
| every vendored module begins with its attribution header | pass: 2,276 of 2,276 (`P2MRelease/Close.lean` is this repository's own) |
| no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern` outside comments | pass: 0 hits |
| no public name (`alias` included) declared by two modules | not met: 26 names in 5 pairs of modules (after the renames), none of which breaks the build (see the renames above); listed in `tools/results/structure_check.json` |

The compile checks what the structural checks could not:
- each solution's type matches the published statement (the `exact` in `p2m_close`);
- the global `@[simp]` attributes, instances and syntax commands that a solution passes on to the modules importing
  it break nothing (they are counted per module in `provenance.json`, under `edits`);
- there are no clashes between unnamed instances.

## Building

Lean is installed with [elan](https://github.com/leanprover/elan); `lean/lean-toolchain` selects v4.33.1.

```bash
cd lean
lake exe cache get              # Mathlib 0df444a: download its build cache
lake build Check Statements     # every self-standing item with `#print axioms`, and the statements (see the builds above)
```

This is the command of the build above. One item and its vendored closure can be built alone, e.g.
`lake build MathProofs.ABCarmichael.forced_conditions`; the statements alone with `lake build Statements`. The
separate closure repository builds with `lake build Check`; its `BUILD.md` gives the time and memory.

## Licences and attribution

- The Lean code is under the Apache License 2.0 (`LICENSE`).
- The papers (`papers/*/tex/`, `papers/*/paper.pdf`) are under CC BY 4.0 (`LICENSES/CC-BY-4.0.txt`).
- The programs, scripts and logs in `papers/*/ancillary/` are under the Apache License 2.0 (`LICENSE`).
- The paper of `papers/2027-pseudoprimes-residue-classes/` vendors in `ancillary/lean/every-base/vendor-cheb/` the platform theorem
  `NumberField.exists_prime_isArithFrobAt_of_isGalois` and the 26 platform items on which it rests, by the platform
  user Claude: all 27 are dated before 2026-09-24 (the cut-off below) and are flagged in `NOTICE`; the source they record on the platform,
  the repository `anthropics/fermats-last-theorem`, is under the Apache License 2.0 (`NOTICE`).
- The vendored Prove2Me content is attributed in `NOTICE`, which lists every vendored item with its name, its
  Prove2Me id, its author's username and a link.
- Prove2Me's terms put public contributions under Apache-2.0 from 2026-09-24 15:55 UTC. The platform records no
  "made public" date, so an item is flagged when its statement, its chosen proof or its bundle is dated before that
  time. In the vendored closure that is **87 items: 60 theorems and 27 definition bundles**, marked
  `[pre-2026-09-24]` in `NOTICE` (list: `tools/results/licence_flags.json`).
  - They are published here with attribution. **Their licence status is not confirmed**, and their authors may ask
    for them to be removed or relicensed.
  - In every flagged theorem the statement itself predates the cut-off, so another choice of proof cannot remove
    the flag. The missions of the sixth and seventh papers add no flagged item under `lean/`. The ninth paper's
    mission added 18 flagged platform theorems with its closure: `Zeta23.StirlingVert.*` (6) and
    `Zeta23.DigammaSeries.*` (7), Stirling's formula for the digamma function; `MertensTheorems.sum_log_div_prime_le`;
    two `NumberField.*` theorems on Dedekind zeta functions;
    `PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip`; and a bound for the Gamma function,
    `Complex.exists_forall_norm_Gamma_le_mul_exp_and_exp_le_mul_norm_Gamma_of_re_mem_Icc_of_one_le_abs_im`. The statement of
    `TaoFivePrimes.mawia_reciprocal_sum_bound`, on which 31 theorems of the sixth paper's mission rest, predates the
    cut-off; the closure repository holds its closure, in which 63 theorems and 15 bundles are flagged (its `NOTICE`
    and `licence_flags.json`).
  - The closures of 446 of the 652 self-standing items hold no flagged item: 236 of the 358 of the ninth paper's mission,
    66 of the 77 of the sixth paper's mission
    (the others hold `SelbergSieve.selberg_bound_simple` and its closure, or the flagged items of
    `ABCarmichael.bombieri_vinogradov` and `ABCarmichael.brun_titchmarsh_mv`), 59 of the 85 of the seventh's, 39 of the
    ABCarmichaelOmega mission
    (`binomial_mode`, `mean_of_product` and its helpers other than `p212d_main_term`, `p212e_engine`,
    `p217b_exists`, `p217d_carmichael_family` and `p217e_far`); the 22 of the Williams-variants mission; of the first paper `forced_conditions`,
    `factor_necessary`, `equidistribution`, `divisor_bound`, `phi_reciprocal_mean` and `h_weight_lemma`; of the
    second `korselt_lemma`, `carmichael_iff_one_one`, `supplyOne_to_supply`, `borel_caratheodory_deriv`,
    `weight_lemma`, `local_limit`, `exact_moment` and `tuples_prescribed_product`; of the order-three mission its 10
    unconditional items (each of the 10 that assume GRH has in its closure the same 26 flagged items as
    `ABCarmichael.grh_prime_sum`).

## Regenerating

The export reads Prove2Me by GET requests only (`tools/p2m_get.py`; token from `PROVE2ME_TOKEN` or the file named
by `PROVE2ME_CREDENTIALS`, never printed or refreshed). `P2M_WORKSPACE` (required) names a Lake workspace pinned to
Mathlib `0df444a` with its packages resolved; the structural checks look up external modules there and the layout
copies its `lake-manifest.json`. `EXPORT` and `VENDOR` are scratch directories.

```bash
cd tools
G=OAI.NumberTheory.GRH.generalized_riemann_hypothesis,OAI.NumberTheory.ERH.extended_riemann_hypothesis
python3 -I export_closure.py inputs/roots_release.json EXPORT --forbid $G --drop-ungrounded-roots \
    --licence-cut 2026-09-24T15:55:00 --derivation-name derivation_noGRHERH.json
python3 -I export_closure.py inputs/roots_release.json EXPORT --forbid $G,TaoFivePrimes.mawia_reciprocal_sum_bound \
    --drop-ungrounded-roots --licence-cut 2026-09-24T15:55:00 --derivation-name derivation_release.json
python3 -I export_closure.py inputs/roots_release.json EXPORT --derivation-name derivation_full.json
python3 -I classify.py EXPORT inputs/roots_by_paper.json classification.json --boundary derivation_noGRHERH.json
python3 -I generate_lake.py EXPORT VENDOR --derivation derivation_release.json --vendor-only
python3 -I check_structure.py EXPORT VENDOR --derivation derivation_release.json
python3 -I licence_check.py EXPORT VENDOR --derivation derivation_release.json
python3 -I release_layout.py EXPORT VENDOR classification.json inputs/mission_items.json ..
    # a mission entry with "layout": "lean-only" (the order-three, Williams-variants and ABCarmichaelOmega missions) gets its Lean
    # files only; its prove2me/<slug>/ and papers/<dir>/ are left as they are; its "helpers" are laid out as items
    # a mission entry with "formal_table" (the second paper) gets its FORMAL.md in the order of the paper's own table
python3 -I check_release.py .. VENDOR/structure_check.json EXPORT VENDOR/licence_flags.json
python3 -I verify_prove2me.py [--solutions] [--credentials FILE] [--out FILE]
python3 -I verify_vendored.py EXPORT derivation_release.json verify.json NAME...   # GET: the closures still as exported
./copy_paper.sh <slug> <source-repo> <paper-dir> <package-commit>   # re-copy a paper, checking its hashes
```

The platform changes over time, so a later export may choose other proofs.
