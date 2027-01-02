# AI assistance disclosure

Verbatim from the paper (tex/manuscript.tex, section "AI assistance disclosure"):

```latex
\section*{AI assistance disclosure}

This work was carried out with Anthropic's Claude models, working as research agents under the author's direction. One
model session examined the conjecture for classes with $\gcd(r,m)$ odd (and, in a first sketch, asserted it for classes with
$\gcd(r,m)$ even); a second wrote out the construction for classes with $\gcd(r,m)$ even and, in doing so, refuted that
assertion and found the counterexamples of Theorem~\ref{thm:counter} and the condition \iiis; a
third, independent session reviewed both parts, proved Theorem~\ref{thm:counter} again by its own argument, checked it
against existing tables, checked every changed step of Proposition~\ref{prop:seedsstar} against \cite{Mel} and \cite{L},
and made wording repairs. A fourth session wrote the Lean formalisation of Theorem~\ref{thm:counter} and
Lemma~\ref{lem:N}, and a fifth, independent session compared its definitions and statements with the published text of
\cite{PW} and found them faithful. A sixth session wrote the first version of this paper. The reviews of the third and
fifth sessions were of the research notes and the Lean files from which this paper was written, not of this text; the
sixth session rewrote the argument for Proposition~\ref{prop:seedsstar} against the text of \cite{Mel} of that time,
which had changed since the third session read it. That version was then read by two further independent sessions, one
checking the proofs against the quoted sources and the other the framing, the credit, the quotations and the
bibliography. They found a gap in one proof (the modulus $W$ in Step~3 of the proof of Lemma~\ref{lem:18star} did not
contain the primes of even exponent in $G$), a wrong cross-reference, an overstatement in the abstract, an inexact
description of a lemma of \cite{Mel} as a correction of one of Larsen's and an inexact account of what the earlier
reviews had read, an example whose primes did not meet the conditions it illustrates, and points of wording; these
were repaired by those two sessions and by a further one, and no theorem, proposition or lemma changed. A third
independent review of that version found no error in a statement or a proof; it found that each class of
Theorem~\ref{thm:counter} is a union of refinements that violate (i) or (iii), that three of the witnesses for (iii) in
Section~\ref{sec:counter} have $k_{2a}=1$, and that two integer tables were described inexactly, which it repaired
together with points of wording, and it asked whether \iiis{} is equivalent to the conditions required of some refinement modulo every multiple of $m$. A
further session then proved Theorem~\ref{thm:stable}, and another Theorem~\ref{thm:bases} and
Proposition~\ref{prop:kill}. Each of these two results was reviewed by an independent session, which found no false
statement; the first review corrected the wording of the form of the conjecture for every base and of the credit to
Pomerance and Wagstaff, and the second, at the suggestion of the session that coordinated the work, replaced an appeal
to Chebotarev's density theorem and to Kummer theory by Lemma~\ref{lem:Z}, which it checked and proved, replaced the imprimitive character $\chi_a$ by $\chip$ in the statements proposed for this paper, and
corrected a claim that certain classes were the least without pseudoprimes. The formal statements and proofs of the
Prove2Me mission of Remark~\ref{rem:lean} were prepared from the Lean files of the fourth session by model sessions.
Further sessions wrote the Lean formalisations of
Theorems~\ref{thm:stable} and~\ref{thm:bases} and of Theorem~\ref{thm:main}(b), and two further independent sessions
compared their statements with the written statements and with the printed text of \cite{PW} and found them faithful;
the forms of the conjecture for one base in the last of these files were added after that comparison. A session then
wrote the second version of this paper, with those results and the repairs of the three reviews of the first version.
An independent session reviewed the second version: it proved the statements new in it again, checked them and the
figures it could test with a program of its own, and found no error in them; it found one expository
sentence that was false as written (it omitted condition (ii)), an abstract that under-stated what is not formally
verified and a count of evaluations described as a count of classes, and it repaired the last two and points of
wording. A further session confirmed that the changes of the second version were as listed. A third version made
the remaining repairs of that review, corrected a sum in the same count and added citations found in a search of
zbMATH Open, and a further session confirmed that these changes were as listed; it found that one sentence on a
theorem of Rotkiewicz had dropped a hypothesis. Meanwhile a session prepared the formalisation of the existence
results: it compared the formal statements of \cite{Mel} with their uses here, and found the elementary auxiliary
primes of Lemmas~\ref{lem:Zplus}--\ref{lem:auxelem} for most bases. An independent session reviewed that work: it
checked the new lemmas line by line and their residue claims and counts with a program of its own, confirmed the
comparison, found no error in a statement or a number, and asked for two repairs that change no statement used here.
Four sessions of Claude Sonnet then wrote a Lean formalisation of the inputs and of the existence results for the bases
that Lemma~\ref{lem:auxelem} reaches, and an independent session compared its statements with this paper, compiled the files
again, recomputed the counts of bases with a program of its own, and found the statements faithful; a further session
of Claude Sonnet then added, on that review's recommendations, the formal statements of Theorem~\ref{thm:stablemain},
of Corollary~\ref{cor:char} and of its last clause. A fourth version stated what is formalised, added
Lemmas~\ref{lem:Zplus}--\ref{lem:auxelem} and Remarks~\ref{rem:elem} and~\ref{rem:lean4}, and restored the dropped
hypothesis. A further session confirmed that these changes were as listed; it found that one sentence attributed to a
review of the formal statements a comparison that an earlier review had made. An independent session reviewed the new
material of that version and the three formal statements just named: it found no error in a statement, a proof or a
number, compared the three formal statements with this paper and found them faithful, repaired an overstatement in the
abstract of what is formally verified and points of wording, and found that each example of where the construction of
Remark~\ref{rem:elem} stops was wrong for one parity of $g$. A fifth version made the repairs that these two reviews
required, and a further session confirmed that these changes were as listed. A session then wrote sixteen formal
statements, of the existence results for every base, of their inputs, among them the weaker form of
Lemma~\ref{lem:aux}, and of some of the elementary results, and an independent session checked them for truth, compared them with this paper, found them
faithful and asked for no change to them. Two sessions of Claude Sonnet then wrote their formal proofs, on the formal
theorems of \cite{Mel} and the platform theorem on Frobenius elements of Section~\ref{ss:notproved}~(4), and an
independent session found that the proved theorems have exactly these statements, built the files again, checked their
axioms, replayed them through Lean's kernel, and found no statement, status or number that needed a change. The present
version states what is now formalised. An independent session reviewed these changes: it found one sentence of
Remark~\ref{rem:lean4} inexact, which was repaired with the wording it gave, and it repaired points of wording; a further
session confirmed that these changes were as listed. All the sessions were of Anthropic's Claude models, of more than one model line. The
author chose the question, directed the work and is responsible for the content. The formal proofs of the results of
\cite{Mel} cited here were also written by models, as described there. Pomerance and Wagstaff have not been contacted.
The paper has not been refereed.
```
