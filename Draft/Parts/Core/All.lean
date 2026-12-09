module

public import Draft.Parts.Core.Base
public import Draft.Parts.Obst.Final

@[expose] public section

/-!
# Theorem 1 from its induction step, and the end of the proof

`coreAll_of_step` turns the induction step `Stmt.CoreStep` into `Stmt.CoreAll` with the base case
of `Parts.Core.Base`.  `final_of_coreStep` composes the goal of the other workspace,
`Stmt.ObstructionTheorem → Stmt.CoreStep`, with Theorem S and checkpoint C.
-/
namespace Seven.Base
open Seven

/-- `Core n` speaks about the orders below `n`, so it is weaker for smaller `n` -/
theorem core_mono {m n : ℕ} (h : n ≤ m) (c : Core m) : Core n := by
  intro A hA h8 hn
  exact c A hA h8 (by omega)

/-- Theorem 1 from its induction step -/
theorem coreAll_of_step (step : Stmt.CoreStep) : Stmt.CoreAll := by
  have up : ∀ k, Core (10 + k) := by
    intro k
    induction k with
    | zero => exact coreBase
    | succ k ih => exact step (10 + k) (by omega) ih
  intro n
  exact core_mono (by omega) (up n)

/-- the main theorem and the milestones A and B from the induction step -/
theorem final_of_step (step : Stmt.CoreStep) :
    Stmt.MainTheorem ∧ Stmt.MilestoneA ∧ Stmt.MilestoneB :=
  Seven.Obst.checkpointC (coreAll_of_step step)

/-- the same from the goal of the other workspace -/
theorem final_of_coreStep (cs : Stmt.ObstructionTheorem → Stmt.CoreStep) :
    Stmt.MainTheorem ∧ Stmt.MilestoneA ∧ Stmt.MilestoneB :=
  final_of_step (cs Seven.Obst.obstructionTheorem)

end Seven.Base
