# AI assistance disclosure

Verbatim from the paper (tex/manuscript.tex, section "AI assistance disclosure"):

```latex
\section*{AI assistance disclosure}

This work was carried out with Anthropic's Claude models, working as research agents under the author's direction.
The models proposed the arguments, read Larsen's paper against them, wrote the proofs and the text, and wrote the
PARI/GP and Go programs of Section~\ref{sec:checks}. The two investigations on which the paper rests (the shift $b$ in
Larsen's construction, and the improvement of his exponent) were each reviewed once by a separate model session, which
found no failing step in the arguments used here and listed repairs; those repairs are incorporated here (the further
step towards $1/90$ was dropped instead, Remark~\ref{rem:190}). The manuscript was then reviewed twice, on
26~December~2026, by fresh model sessions of the same model family as the writer: a check of every proof step that the
paper changes or adds, which confirmed the observation on Larsen's Lemma~18 made while writing, and a check of the framing, the credit and the bibliography. Their
repairs are incorporated. Version~2 added Theorem~\ref{thm:C}, Section~\ref{ss:reduced} and the
remark after Table~\ref{tab:mult}; they were derived by a further exploration at the author's request and checked by one
independent model session on 26~December~2026. Version~2 was then examined on 26~December~2026 by a further
independent session of the same model family, which checked every new proof and the framing and found them correct
after wording repairs; it also checked the count of $43$ classes in Section~\ref{ss:reduced} independently.
Version~3 added Section~\ref{sec:compat}, with Theorems~\ref{thm:Bplus} and~\ref{thm:D} and
Corollaries~\ref{cor:D} and~\ref{cor:one}, at the author's request. Its argument was found by a further exploration on
28~December~2026 and reviewed once, as a sketch, by an independent model session of the same model family, which found
it correct after repairs, pointed to the credits to Larsen and Wright, Matom\"aki and Iwaniec, and reproduced the census
of Remark~\ref{rem:census} with programs of its own; its repairs are incorporated. The full proofs of
Proposition~\ref{prop:P4plus} and Lemma~\ref{lem:split} were then written and reviewed once, on 28~December~2026, by a
further independent session of the same model family. That review found them correct after one added justification
(the Davenport bound in the proof of Proposition~\ref{prop:P4plus}); found that the step of \cite[p.~50]{L} on
residues modulo $12$ fails, which led to Lemma~\ref{lem:third} (the same failure had been found independently while the
statements were formalised for the mission mentioned below); and found the point on p.~46 of \cite{L} recorded in
the remark after Fact~\ref{F:S8}. Its repairs are incorporated. The point on p.~46 was then examined by a further
exploration, which wrote the repair of Section~\ref{ss:count}; an independent session of the same model family reviewed
that repair once and found it correct, and checked Larsen's genericity statement (Fact~\ref{F:S8}(a)) in outline.
Lemma~\ref{lem:third}, the Davenport bound (Lemma~\ref{lem:dav}) and Section~\ref{ss:count} as written here, with the
text that reports them, were reviewed once more, on 29~December~2026, by a further independent session of the same
model family, which found them correct after wording repairs and one citation repair (the source of the bound in
Lemma~\ref{lem:dav}); those repairs are incorporated. That the source cited for \eqref{eq:BR} does not cover the
characters used in Larsen's proof of Fact~\ref{F:S7}(c) was found while the steps of his Section~7 that
Section~\ref{sec:seeds} uses were being formalised; the argument that replaces that step was checked once by an
independent model session and then reviewed, on 30~December~2026, by a further independent session of the same model
family, which found it correct after repairs; those repairs are incorporated, and the text of Lemma~\ref{lem:oddk2} and
of the changes that follow from it was then compared with the reviewed argument by a third session. The argument of
Section~\ref{ss:nc}, which avoids Larsen's Proposition~6, was found on 30~December~2026 by a further exploration, at the
author's request, and reviewed once by an independent session of the same model family, which found it correct after
repairs (the choice of $\sigma_r$ in Lemma~\ref{lem:nc-field}, the derivation of Lemma~\ref{lem:nc-m}, the restriction to
conductors prime to $r$, and explicit constants for the window of Corollary~\ref{cor:nc}) and confirmed that the argument
gives the exceptional set $\eps x/(\log x)^2$; a further session checked these repairs, and they are incorporated. The
missing range in the proof of Proposition~\ref{prop:condB} was found while its sieve counts were formalised. The
statements of Theorems~\ref{thm:A}, \ref{thm:B}, \ref{thm:C}, \ref{thm:Bplus} and~\ref{thm:D}, of
Corollaries~\ref{cor:A}, \ref{cor:D} and~\ref{cor:one}, of the conditional Proposition~\ref{prop:condB}, and of the results
on which they rest have since been formalised in Lean~4 with Mathlib, in a mission on the Prove2Me platform, and all of
them have been proved there (30~December~2026); Appendix~\ref{app:formal} describes them. The formal proofs assume no
published result: where the paper cites one, they prove it (for Section~\ref{ss:nc}, see Remark~\ref{rem:nc-lean}; the
lower bound of Iwaniec's half-dimensional sieve used in Lemma~\ref{lem:split} is also proved there) or import a proof
already on the platform. They follow the arguments of the paper up to differences of detail, except in three places where
they take another route: Proposition~\ref{prop:P4plus} is proved by averaging over a subgroup, without
Lemma~\ref{lem:sq}; Corollary~\ref{cor:D}(b) without Erd\H os's count; and Theorem~\ref{thm:D} with Larsen's class taken
modulo $\lcm(m/g,\lambda(g))$, through Lemma~\ref{lem:witness}. Where the formalisation showed that the text was wrong or weaker than needed, the text was then
revised to agree with it: the count of the cofactors (Lemma~\ref{lem:S5}, with the window for the large prime of $k/2$,
the parameters of Larsen's Lemma~2 and the larger $R_2$, and the uses of the count in Section~\ref{sec:seeds}), the
hypothesis $\delta>4\iota$ of Proposition~\ref{prop:BV}, the hypothesis $q_0>0$ of Proposition~\ref{prop:seeds}, and a
bound in the proof of Lemma~\ref{lem:L7}; and two simplifications that the formal proof uses were written in, Fact~\ref{F:Kstar}
for every cofactor (the remark after it) and Proposition~\ref{prop:seeds} for every $\ell_0$ (the paragraph after the
proof of Theorem~\ref{thm:Bplus}). These revisions, and the completion of the proof of Proposition~\ref{prop:condB}, were
then reviewed, on 30~December~2026, by a further independent session of the same model family, which found them correct
after wording repairs; the text of Section~\ref{ss:nc} was reviewed in the same way by another such session. Those
repairs are incorporated. After these two reviews the abstract was shortened; the proof map of
Section~\ref{ss:plan} and Appendix~\ref{app:formal} were added; citations and credits were added in
Sections~\ref{sec:intro} and~\ref{ss:sieve}, and the search behind the statements of priority in
Section~\ref{ss:credit} was extended to zbMATH Open; the count of the cofactors in Section~5 of \cite{L} was moved, in
Section~\ref{ss:credit}, from the harmless slips to those repaired here; the estimate behind the covering bound in the
proof of Lemma~\ref{lem:F11a} was written out; and the condition on $\iota$ in Remark~\ref{rem:ten} was made explicit.
No statement was changed, and no number. These changes were then checked, on 30~December~2026, by a further
independent session, which confirmed that no statement or number was changed and found the new text correct after
wording repairs; those repairs are incorporated. Theorems~\ref{thm:everyb} and~\ref{thm:lc}, Corollary~\ref{cor:everyb},
Sections~\ref{ss:everyb} and~\ref{ss:lc} and the form of Lemma~\ref{lem:split} for $p+1$ were then added, on
30~December~2026, at the author's request. Their arguments were found by two further explorations and each was reviewed
once, as a sketch, by an independent session of the same model family, which found it correct after repairs (among
them that the form of Lemma~\ref{lem:split} for $p+1$ be written out, with Lemma~\ref{lem:L3minus} for the prime pairs,
and that no statement of the earlier text be changed); those repairs are incorporated. With these additions
Lemma~\ref{lem:split} is stated for both signs, its proof uses Fact~\ref{F:L3} and Lemma~\ref{lem:L3minus} for the prime
pairs in place of Halberstam and Richert's Theorem~3.12 (which changes the constants inside that proof), and
Hypothesis~\ref{hyp:LS} and Proposition~\ref{prop:condB} are no longer needed for any result, as the end of
Remark~\ref{rem:prop6} now also says; no other statement of the earlier text was changed, and no result was renumbered.
The statements of
Theorems~\ref{thm:everyb} and~\ref{thm:lc}, Corollary~\ref{cor:everyb} and the results of Sections~\ref{ss:everyb}
and~\ref{ss:lc} have since been formalised and proved in the same mission (Appendix~\ref{app:formal}). The text of these
additions was then reviewed, on 30~December~2026, by a further independent session of the same model family, which
checked every new proof, the agreement of the new statements with their formal counterparts and the unchanged numbering,
found no mathematical error, and passed the text after wording repairs; those repairs are incorporated. The formal
statuses and the counts of Appendix~\ref{app:formal} were then brought up to date, and the computations for
Sections~\ref{ss:everyb} and~\ref{ss:lc} were listed in Section~\ref{sec:checks}; that text was read again with the rest
of the paper, as described below.
Corollary~\ref{cor:lcliminf}, Lemma~\ref{lem:erdosplus}, Theorem~\ref{thm:ab}, Corollaries~\ref{cor:abreduced}
and~\ref{cor:abdivisor} and Section~\ref{ss:abcompat} were then added, on 31~December~2026, at the author's request. The
argument of Section~\ref{ss:abcompat} was found by a further exploration and reviewed once by an independent session of
the same model family, which found every step correct and asked for repairs to its illustrative computations and its
wording; a further session confirmed the repaired computations, and the repairs are incorporated. The argument of
Lemma~\ref{lem:erdosplus} and Corollary~\ref{cor:lcliminf} was derived when they were formalised; its formal proofs are
those of Table~\ref{tab:formal4}. The formal statements of these additions were read back blind before their proofs were
written. The text of these additions, the proof of Lemma~\ref{lem:erdosplus} included, was then reviewed, on
31~December~2026, by a further independent session of the same model family, which checked every new proof and the
agreement of the new statements with their formal counterparts, found no mathematical error apart from one step of the
proof of Lemma~\ref{lem:erdosplus}, which needs $Y$ and $Z$ to be integers, and asked for the correction of one count in
Section~\ref{sec:checks} and for repairs of wording. The paper as a whole was then read once more, on the same day, by
another independent session of the same model family, which checked a sample of the proofs line by line, the
cross-references and the citations that it could open, found no mathematical error, and asked for repairs of status
sentences, of wording and of notation. Those repairs are incorporated.
The formal proofs import theorems already
proved on
the platform, and the dependencies of these imports were checked not to include a proof that rests on the Riemann
hypothesis or one of its generalisations. A public mission on the
Prove2Me platform with statements from Larsen's paper and the routes of Sections~\ref{ss:count} and~\ref{sec:compat} has
been prepared; the proofs there are left to other contributors. The author set the questions, directed the work and is
responsible for the content. The paper has not been refereed. This is the version of 31~December~2026.
```
