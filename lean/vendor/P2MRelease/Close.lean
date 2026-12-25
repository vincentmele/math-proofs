import Lean
/-!
`p2m_close e` closes a goal stated with binders before the colon by reverting every local hypothesis and then
`exact e`. It is used in `Theorems/Thm_*.lean` to prove a platform statement, kept verbatim, from the accepted
solution, whose type is the same `∀`-statement. Meta code only: it adds no axiom.
-/
open Lean Elab Tactic Meta

elab "p2m_close " e:term : tactic => withMainContext do
  let lctx ← getLCtx
  let fvs := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g) ← (← getMainGoal).revert fvs (preserveOrder := true)
  replaceMainGoal [g]
  withMainContext do
    evalTactic (← `(tactic| exact $e))

example (n : Nat) (_h : 0 < n) : 0 < n + 1 := by
  p2m_close @(fun (m : Nat) (_ : 0 < m) => Nat.succ_pos m)
