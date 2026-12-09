module

public import Draft.Core.BlockingDichotomy
public import Draft.Core.SingletonTree
public import Draft.Core.EndRobust
public import Draft.Core.CleanCycle
public import Draft.Core.TwoSiteTree
public import Draft.Core.InductionGeometry
public import Draft.Core.GeometryStep
public import Draft.Core.ElementaryGatesFromG1
public import Draft.Core.RefereeG1.All
public import Draft.Parts.Core.All

@[expose] public section

/-!
# The induction step for cubic orientations

The source component of a least failure supplies the three geometric cases
of §15. The clean-cycle exclusion is §9.2, the one-vertex case is §9.3, and
§§10–14 treat closed trees of order at least two.
-/

open Seven

/-- Assemble the exact-order induction once the three local exclusions and
the girth bound have been supplied. -/
theorem core_step_of_blocking
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (girth : ∀ n G, CoreFailure n G → Girth5 G)
    (cycle : ∀ n G, CoreFailure n G → ∀ K ⊆ supp G, ∀ s p l, ¬ CleanBlockingCycle G K s p l)
    (singleton : ∀ n G, CoreFailure n G → ∀ K ⊆ supp G, K.card = 1 → ¬ ClosedBlockingTree G K)
    (tree : ∀ n G, CoreFailure n G → ∀ K ⊆ supp G, 2 ≤ K.card → ¬ ClosedBlockingTree G K) :
    Stmt.CoreStep := by
  apply coreStep_of_no_failure
  intro n G failure
  obtain ⟨K, sub, closed | ⟨s, p, l, ring⟩⟩ :=
    failure.blocking_dichotomy theoremS ends (girth n G failure)
  · by_cases one : K.card = 1
    · exact singleton n G failure K sub one closed
    · have nonempty := Finset.card_pos.2 closed.source.nonempty
      exact tree n G failure K sub (by omega) closed
  · exact cycle n G failure K sub s p l ring


/-- The request-end bound and the singleton case are now unconditional.
The remaining hypotheses concern the geometry of an exact-order failure. -/
theorem core_step_of_geometry
    (theoremS : Stmt.ObstructionTheorem)
    (girth : ∀ n G, CoreFailure n G → Girth5 G)
    (separate : ∀ n G, CoreFailure n G → NoSharedPentagon G)
    (cycle : ∀ n G, CoreFailure n G → ∀ K ⊆ supp G, ∀ s p l, ¬ CleanBlockingCycle G K s p l)
    (tree : ∀ n G, CoreFailure n G → ∀ K ⊆ supp G, 2 ≤ K.card → ¬ ClosedBlockingTree G K) :
    Stmt.CoreStep :=
  core_step_of_blocking theoremS short_after_erase girth cycle
    (fun n G h _ sub one => h.no_singleton_tree theoremS (girth n G h) (separate n G h) sub one) tree

/-- The ring, singleton and two-site exclusions leave only closed trees
of order at least three. -/
theorem core_step_of_large_trees
    (theoremS : Stmt.ObstructionTheorem)
    (girth : ∀ n G, CoreFailure n G → Girth5 G)
    (separate : ∀ n G, CoreFailure n G → NoSharedPentagon G)
    (tree : ∀ n G, CoreFailure n G → ∀ K ⊆ supp G, 3 ≤ K.card → ¬ ClosedBlockingTree G K) :
    Stmt.CoreStep :=
  core_step_of_geometry theoremS girth separate
    (fun n G h _ _ _ _ _ => h.no_clean_cycle theoremS (girth n G h) (separate n G h))
    (fun n G h K sub large closed => by
      by_cases two : K.card = 2
      · exact h.no_two_tree theoremS (girth n G h) (separate n G h) two closed
      · exact tree n G h K sub (by omega) closed)

/-- The exact-order induction step of Theorem 1, using Theorem S below
the order of the putative counterexample. -/
theorem core_step : Seven.Stmt.ObstructionTheorem → Seven.Stmt.CoreStep :=
  fun theoremS => Seven.coreStep_of_elementary_table theoremS
    (Seven.GateCore.elementary_table_of_g1 Seven.GateG1.rows Seven.GateG1.full_rows)

/-- Theorem 1 for every order: the base case and the induction step. -/
theorem core_all : Seven.Stmt.CoreAll :=
  Seven.Base.coreAll_of_step (core_step Seven.Obst.obstructionTheorem)

/-- The characterization of the orientations that map to the Paley tournament. -/
theorem main_theorem : Seven.Stmt.MainTheorem := (Seven.Base.final_of_coreStep core_step).1

/-- Milestone A. -/
theorem milestone_a : Seven.Stmt.MilestoneA := (Seven.Base.final_of_coreStep core_step).2.1

/-- Milestone B. -/
theorem milestone_b : Seven.Stmt.MilestoneB := (Seven.Base.final_of_coreStep core_step).2.2
