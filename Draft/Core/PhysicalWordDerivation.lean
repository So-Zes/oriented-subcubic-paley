module

public import Draft.Core.TruncationRows
public import Draft.Core.ForkSharedWord
public import Draft.Core.ForkSpanningWord

@[expose] public section

/-! # The physical extension words of a selected blocking tree -/

variable {scalarRows : Seven.OneOpen.State → ℕ} {fixedRows : Bool → Seven.OneOpen.Front → Prop}

namespace Seven.LegCut

open Finset InducedClusters PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}

theorem physical_word_rows_of_tables [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] [OneOpen.Truncated.EndRows fixedRows] (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase) :
    AllWordRows T ctx d clean hK oH dH same := by
  apply physical_word_rows_of_fork T ctx d clean hK oH dH same failure S ends
  intro ps ok C D b range e active short xs last order
  cases sel with
  | left | right => contradiction
  | full complete =>
    by_cases long : ∃ m ∈ C.openRuns, Spans (legs:=legs) (girth:=girth) (.full complete) m
    · obtain ⟨m,run,span⟩ := long
      exact fork_with_span complete T ctx d clean hK oH dH same C ok failure S ends range active short run span order
    · exact fork_without_span complete T ctx d clean hK oH dH same C ok failure S ends range
        (fun m hm cover => long ⟨m,hm,cover⟩) order

end Seven.LegCut
