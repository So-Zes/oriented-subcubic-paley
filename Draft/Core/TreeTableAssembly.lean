module

public import Draft.Core.GateNamedBank
public import Draft.Core.EndGateJoinRule
public import Draft.Core.LongTree

@[expose] public section

/-!
# Colouring the physical cut of a large closed tree

The word certificate uses the actual boundary names of the selected cut.
A violated cluster on that cut either uses an elementary row, joins two
labelled ends, or closes those ends by a seam. The two latter extensions
follow from the same signed width table.
-/

namespace Seven

open InducedClusters

/-- Extension on the chosen path, with its actual moves and boundary colours. -/
def PhysicalWordTheorem : Prop :=
  ∀ {n : ℕ} {G : ArcPin.ArcSet} {K : Finset ℕ}, CoreFailure n G → Stmt.ObstructionTheorem →
    ShortAfterErase → NoSharedPentagon G → PentagonBlocks G → 3 ≤ K.card →
    ∀ {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
      (L : TreeLegs G K u w mid br) (g : Girth5 G) (ctx : TreeContext G K) (d : Subcubic G)
      (clean : NoGoodRun G K) (inside : K ⊆ supp G) (sel : (L.runIndex g).Selection),
      let T := LegCut.catalog sel ctx d clean
      ∀ (legal : Oriented T.family.graph) (bound : Subcubic T.family.graph) (same : SameSupport T.family.graph),
        LegCut.WordRows T ctx d clean inside legal bound same

theorem treeTables_of_physical_word (words : PhysicalWordTheorem)
    (elementary : GateCore.ElementaryTable) (counts : EndGate.Rows) : TreeTables := by
  intro n G K failure theoremS noMap attach pivot ends tips sep pent many u w mid br
    route girth ctx deg clean inside sel
  let T := LegCut.catalog sel ctx deg clean
  change ∀ (legal : Oriented T.family.graph) (bound : Subcubic T.family.graph) (same : SameSupport T.family.graph),
    LegCut.WordRows T ctx deg clean inside legal bound same ∧
      (LegCut.reduction T ctx deg clean inside legal bound same).GateCases
  intro legal bound same
  refine ⟨words failure theoremS ends sep pent many route girth ctx deg clean inside sel legal bound same, ?_⟩
  apply LegCut.cluster_gates T ctx deg clean inside legal bound same failure theoremS noMap attach tips pivot sep
    (EndGate.two_of_rows counts) (EndGate.necklace_of_rows counts)
  exact LegCut.elementary_banks T ctx deg clean inside legal bound same noMap sep elementary

end Seven
