module

public import Draft.Core.InductionGeometry
public import Draft.Core.TreeTableAssembly
public import Draft.Core.PivotNames
public import Draft.Parts.Obst.Beta
public import Draft.Parts.Obst.NoMap

@[expose] public section

/-!
# Structural induction on the actual obstruction and the physical row tables

The signed pivot and the non-colourability of every obstruction are supplied
by the obstruction library. A large closed tree uses the physical word, the
elementary exterior, and the table for the two ends of a chain. The other
source components are already excluded by the three pentagon surgeries.
-/

namespace Seven
open PentagonUnion

theorem obstruction_directed_pivot : DirectedObstructionPivot := by
  intro S z bad oriented present thin
  exact Obst.obs_pivot bad oriented present thin

/-- The induction with the obstruction primitives discharged on the actual graph. -/
theorem coreStep_of_physical_tables (s : Stmt.ObstructionTheorem)
    (girth : ∀ n G, CoreFailure n G → Girth5 G)
    (theta : Theta.NamedRows) (limbs : ThreeLimb.Library)
    (five : StrategyRows limbs Overlap.Slots5.layout) (six : StrategyRows limbs Overlap.Slots6.layout)
    (through : LimbMasks.Library)
    (colours : ∀ t : Through.Colour.Signs, ∃ a, Through.Colour.checked through t a = true)
    (frames : Through.Frame.ModelTable) (words : PhysicalWordTheorem)
    (elementary : GateCore.ElementaryTable) (counts : EndGate.Rows) : Stmt.CoreStep :=
  coreStep_of_surgery_rows s girth theta limbs five six through colours frames
    (fun _ _ _ h g sep pent tree sub large => h.no_long_tree s obstructionNoMap
      obstructionCut obstruction_directed_pivot.named short_after_erase obstruction_tip_square
      g sep pent tree sub large (treeTables_of_physical_word words elementary counts))

end Seven
