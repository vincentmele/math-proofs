# AI assistance disclosure

Verbatim from the paper (tex/manuscript.tex, section "AI assistance disclosure"):

```latex
\section*{AI assistance disclosure}

This work was carried out with Anthropic's Claude models, working as research agents under the author's
direction. The models derived the criterion and the bounds, wrote the proofs and the text, wrote the
programs of the census and the script of checks, and reviewed one another's work in separate sessions. The
author chose the question, directed the work and is responsible for the content. An independent model
session reviewed the criterion and its corollaries, the density identity, the census and the outlines of the
bounds of the first version; it reproduced the census up to $10^{10}$ with its own programs, found an error in
one construction (a fixed free prime that, for large parameters, belonged to the set of primes it had to
avoid), and listed repairs. Two further independent sessions reviewed the first version of this manuscript,
which proved only the bounds $x(\log x)^{-\eps}\ll_\eps V_1(x)\ll x\exp(-0.9(\log\log x)^{1/3})$: one
checked the proofs of all sections against the quoted sources and found them correct, and the other checked
the framing, the credit, the quotations and the bibliography. The asymptotic formula of
Theorem~\ref{thm:main}(ii) and the arguments of Sections~\ref{sec:lower} and~\ref{sec:upper} were then derived
in an exploration by a further session, at the author's request to look for improvements, and on 26
December 2026 one independent session examined them, in the form in which that exploration wrote them, and
found both bounds correct. On the same day two further independent sessions examined this second
version: one checked every new proof, including those of Sections~\ref{sec:lower} and~\ref{sec:upper},
against the quoted sources and found them correct, and the other checked the framing, the credit, the
quotations and the bibliography. All reviewers were fresh sessions of the same model family as the sessions
that wrote the work.

The models also wrote Lean formalisations of the statements of this paper and of their proofs, which were
submitted to the Prove2Me platform at the author's direction, in the mission
\url{https://prove2.me/missions/7562bf64-bbd4-403d-9c96-ddb5e8cb0536}. Every theorem, proposition, corollary
and lemma of this paper has a formal statement there whose proof the platform's verifier has accepted;
Lemmas~\ref{lem:brun} and~\ref{lem:bv} are stated in the special cases that the proofs use, and the numerical value of $\kappa_0$ (in Lemma~\ref{lem:kappa} and in
Theorem~\ref{thm:main}(ii)) in the form $1.8<\kappa_0<1.81$. Some of the formal proofs import theorems
already proved on the platform outside this mission: forms of Selberg's upper bound sieve, of the theorems of
Bombieri and Vinogradov, of Brun and Titchmarsh and of Siegel and Walfisz, and of Mertens' formulae. The accepted proofs can be chosen so that none uses the platform's formal proofs of the Riemann hypothesis or of its generalised or extended forms. In every choice, the formal proofs of Theorem~\ref{thm:main}(ii), Corollary~\ref{cor:density}, Lemmas~\ref{lem:brun}, \ref{lem:rankin-low}--\ref{lem:shifted} and~\ref{lem:bad}, Proposition~\ref{prop:lower}, Corollary~\ref{cor:lower} and the bound (3.2) of Halberstam and Richert quoted in Section~\ref{ss:hr} rest, through the platform's explicit form of Mertens' formula \cite[(2.15)]{IK}, on the platform's formal proofs, by other contributors, that $\zeta(s)$ and certain Dirichlet and Hecke $L$-functions do not vanish for $\operatorname{Re}s>7/8$; those proofs have not been refereed (this describes the platform as it stood on 27 December 2026). The proofs in this paper use no such result: they rest on the product formula of Fiori and Shallue (Theorem~\ref{thm:fs}), on elementary arguments and on the classical results quoted in Section~\ref{ss:hr}. The mission also contains ten statements of the first version of this paper, which this version
does not use; eight of them are proved there and two are not. The formal statements, the accepted proofs and a table that matches them to the
statements of this paper are in the folders \nolinkurl{papers/2026-frobenius-liars/} and
\nolinkurl{prove2me/frobenius-liars/} of \url{https://github.com/vincentmele/math-proofs}. The paper has not
been refereed.
```
