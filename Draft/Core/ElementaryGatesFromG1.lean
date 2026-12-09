module

public import Draft.Core.GateNamedBank
public import Draft.Core.GateRowsData.K4CompactDispatch
public import Draft.Core.GateRowsData.alpha1betaCompactDispatch
public import Draft.Core.GateRowsData.gamma0betaCompactDispatch
public import Draft.Core.GateRowsData.beta1betaCompactDispatch
public import Draft.Core.GateRowsData.prism0G1Dispatch
public import Draft.Core.GateRowsData.prism1G1Dispatch
public import Draft.Core.GateRowsData.doubleK4G1Dispatch
public import Draft.Core.GateRowsData.cubeG1Dispatch
public import Draft.Core.GateRowsData.K33_0ReceiptDispatch
public import Draft.Core.GateRowsData.K33_1ReceiptDispatch
public import Draft.Core.GateRowsData.alpha1betaRevCompactDispatch
public import Draft.Core.GateRowsData.prism1RevG1Dispatch
public import Draft.Core.GateRowsData.doubleK4RevG1Dispatch

@[expose] public section

/-! # The thirteen numbered elementary cases of the long-tree gate -/

namespace Seven.GateCore

theorem elementary_table_of_g1 (partner : G1Rows) (full : G1FullRows) : ElementaryTable := by
  intro j
  fin_cases j
  · exact K4CompactDispatch.extension partner
  · exact alpha1betaCompactDispatch.extension partner
  · exact gamma0betaCompactDispatch.extension partner
  · exact beta1betaCompactDispatch.extension partner
  · exact prism0G1Dispatch.extension partner
  · exact prism1G1Dispatch.extension partner
  · exact doubleK4G1Dispatch.extension partner
  · exact cubeG1Dispatch.extension partner
  · exact K33_0ReceiptDispatch.extension partner full
  · exact K33_1ReceiptDispatch.extension partner
  · exact alpha1betaRevCompactDispatch.extension partner
  · exact prism1RevG1Dispatch.extension partner full
  · exact doubleK4RevG1Dispatch.extension partner full

end Seven.GateCore

namespace Seven.LegCut

open Finset GateCore InducedClusters GateTable

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
    (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (legal : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph)

/-- Every actually violated elementary cluster has a signed gate extension. -/
theorem elementary_gates_of_g1 (partner : G1Rows) (full : G1FullRows) (noMap : Stmt.ObstructionNoMap) (sep : NoSharedPentagon G) :
    ElementaryGates T ctx d clean hK legal dH same :=
  elementary_banks T ctx d clean hK legal dH same noMap sep (GateCore.elementary_table_of_g1 partner full)

end Seven.LegCut
