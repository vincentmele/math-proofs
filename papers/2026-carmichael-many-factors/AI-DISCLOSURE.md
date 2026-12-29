# AI assistance disclosure

Verbatim from the paper (tex/manuscript.tex, section "AI assistance disclosure"):

```latex
\section*{AI assistance disclosure}

This work was carried out with Anthropic's Claude models, working as research agents under the author's direction. The
models proposed the arguments, wrote the proofs and the text, checked the numerical constants of the proofs with PARI/GP,
made the computations of Section~\ref{sec:census} with programs in Go and PARI/GP, and reviewed one another's work in
separate sessions. The author set the questions, directed the work and is responsible for the content. For the results of the
first version of this paper (Theorems~\ref{thm:main}, \ref{thm:oneB} and~\ref{thm:scale} and
Corollary~\ref{cor:2a}), a sketch of the argument was first reviewed by an independent model session, which found
no failing step and listed the steps that a written proof had to supply; on 26 December 2026 the first version as
written was reviewed by two further fresh model sessions, of the same model family as the writer: a check of
every statement and proof, which found no error in a statement or a proof, and a check of the framing, credit,
quotations and bibliography, whose repairs were made. The results added in this version
(Theorems~\ref{thm:grh}, \ref{thm:hier}, \ref{thm:below} and~\ref{thm:upper}, Corollaries~\ref{cor:mont}
and~\ref{cor:lambda}, Sections~\ref{sec:two} and~\ref{sec:upper}, and the new lemmas of Sections~\ref{sec:quoted}
and~\ref{sec:supply}) came from a further exploration made at the author's request; on 26 December 2026 one
independent model session, of the same family, examined the derivations of these theorems in the form in which that
exploration wrote them, and found them correct, one of them after a repair of its proof that this version makes. On 26 December 2026 two further fresh model sessions, of the same family, examined this version as
written: a check of every new or changed statement and of its proof, which found each correct as stated, and a
check of the framing, credit, quotations and bibliography, whose repairs were made; on 27 December 2026 a further
session confirmed the repairs of both.

The models also wrote Lean formalisations of the statements of this paper and of their proofs, which were
submitted to the Prove2Me platform at the author's direction, in the mission
\url{https://prove2.me/missions/2ab9b785-f68c-4693-8ebb-33a16141967d}. Every theorem, proposition, corollary
and lemma of this paper except Lemma~\ref{lem:Qmean}, which is used only in the proof of
Lemma~\ref{lem:corrF}, has a formal statement there whose proof the platform's verifier has accepted.
Lemmas~\ref{lem:grh}, \ref{lem:few}, \ref{lem:binom}(i), \ref{lem:mean}, \ref{lem:corr} and~\ref{lem:lich},
quoted from earlier papers, are linked to theorems already proved on the platform for the author's earlier papers,
Lemma~\ref{lem:grh}
in a more general form and Lemma~\ref{lem:lich} for $a>0$, which covers the case $a=1$ used here; the asymptotic
statements are formalised in equivalent forms with an explicit $\eps$, and some steps of the proofs in
Sections~\ref{sec:two} and~\ref{sec:upper} as theorems of their own. The formal statements of the results that
assume the generalised Riemann hypothesis take it as a hypothesis (the platform's statement
\nolinkurl{ABCarmichael.GRHStatement}); two further formal statements, which are not results of this paper,
discharge that hypothesis in Theorems~\ref{thm:grh} and~\ref{thm:main} with the platform's formal proof of GRH,
which has not been refereed. For the statements of this paper other than Lemma~\ref{lem:lich}, Theorem~\ref{thm:grh} and Corollary~\ref{cor:lambda}(iii), the accepted proofs can be chosen so that none uses the platform's formal proofs of the Riemann hypothesis or of its generalised or extended forms. In every choice, the platform's formal proof of Lemma~\ref{lem:lich}, and through it the formal proofs of Theorem~\ref{thm:grh} and Corollary~\ref{cor:lambda}(iii), rest on the platform's formal proofs of the Riemann hypothesis and of the generalised Riemann hypothesis, by other contributors, which have not been refereed (this describes the platform as it stood on 27 December 2026); the proofs in this paper of Theorem~\ref{thm:grh} and Corollary~\ref{cor:lambda}(iii) use, besides GRH as the stated hypothesis, only unconditional results, Lichtman's theorem \cite[Theorem~1.1]{Lic} among them (Section~\ref{ss:notproved}(i)). The formal statements, the accepted proofs and a table that matches them to the
statements of this paper are in the folders \nolinkurl{papers/2026-carmichael-many-factors/} and
\nolinkurl{prove2me/carmichael-many-factors/} of \url{https://github.com/vincentmele/math-proofs}. The paper has
not been refereed.
```
