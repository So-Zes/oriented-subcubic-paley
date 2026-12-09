module

public import Draft.Core.GateBudgetData
public import Draft.Core.PrintedCounts
public import Draft.Core.LegGateShapes

@[expose] public section

/-! # The six counts to be checked by the elementary gate rows

Both low-count alternatives follow directly from a lower bound on
effective physical moves. At a fork, at most six effective moves remain;
the cases with one or two runs use the sharper bounds of five or four.
-/

namespace Seven.LegCut

open Finset InducedClusters GateCore GateTable

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
variable (T : MoveCatalog G K (sites sel) (arms sel)) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (hK : K ⊆ supp G) (legal : Oriented T.family.graph) (dH : Subcubic T.family.graph)
    (same : SameSupport T.family.graph)
local notation "R" => reduction T ctx d clean hK legal dH same

theorem printed_budget (i : Index T.family.graph) (A : Printing (cluster i)) (viol : (R).Violation i) :
    RowBudget A.kind (mode T.family A.name) := by
  obtain ⟨runs,good⟩ := printed_counts T ctx d clean hK legal dH same i A
  have total : ((R).onCluster i ∩ (R).runs).card ≤ (R).runCount :=
    (card_le_card inter_subset_right).trans (R).runs_le
  unfold RowBudget
  dsimp only
  cases viol with
  | few hr he => exact Or.inl ⟨runs.symm ▸ hr,good.trans he⟩
  | many hr he => exact Or.inr (Or.inl ⟨runs.symm ▸ hr,good.trans he⟩)
  | zero _ _ range count used =>
    have budget := (R).budget
    rw [range] at budget
    change (R).forbidden.card+(R).runCount≤6 at budget
    have bounded := card_le_card used
    omega
  | one _ _ _ count five all =>
    have bounded := congrArg Finset.card all
    omega
  | two _ _ _ count four _ all =>
    have bounded := congrArg Finset.card all
    omega

theorem elementary_of_numbered (noMap : Stmt.ObstructionNoMap) (sep : NoSharedPentagon G)
    (rows : ∀ (i : Index T.family.graph) (A : Printing (cluster i)),
      RowBudget A.kind (mode T.family A.name) →
      Girth5 (skeleton (arcs A.kind).toFinset (mode T.family A.name)) →
      NoSharedPentagon (skeleton (arcs A.kind).toFinset (mode T.family A.name)) →
      T.family.GateRow ctx.oriented clean (cluster i)) :
    ElementaryGates T ctx d clean hK legal dH same := by
  intro i violated actual
  obtain ⟨A⟩ := cluster_printed i noMap legal dH actual
  have sub : ren A.name (arcs A.kind).toFinset ⊆ T.family.graph := A.graph ▸ subset i
  obtain ⟨girth',separate⟩ := placement_legal T.family A.name sub A.injective girth sep
  exact rows i A (printed_budget T ctx d clean hK legal dH same i A violated) girth' separate

end Seven.LegCut
