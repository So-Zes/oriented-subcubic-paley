module

public import Draft.Core.PhysicalWordDerivation
public import Draft.Core.ResolvedPairRows
public import Draft.Core.TruncatedFront
public import Draft.Core.LongTree

@[expose] public section

/-! # The physical extension words of a selected blocking tree -/

namespace Seven.LegCut

open Finset InducedClusters PathWord

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}

theorem physical_word_rows (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (oH : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph) {n : ℕ} (failure : CoreFailure n G) (S : Stmt.ObstructionTheorem) (ends : ShortAfterErase) :
    WordRows T ctx d clean hK oH dH same := by
  intro ps ok
  exact physical_word_rows_of_tables (scalarRows := OneOpen.record) (fixedRows := OneOpen.Truncated.Covered)
    T ctx d clean hK oH dH same failure S ends ps ok (modes T ctx d clean hK oH dH same ok)

end Seven.LegCut
