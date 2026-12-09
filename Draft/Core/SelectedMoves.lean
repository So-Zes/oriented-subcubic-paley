module

public import Draft.Core.SelectedPairs
public import Draft.Core.MoveDegree
public import Draft.Core.MoveOpposition

@[expose] public section

/-! # Orientation and degree of the selected exterior -/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
  {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}

local notation "P" => legs.runIndex girth

/-- Lemma 11.1 on the selected graph: no opposite arcs, degree at most three, and a reserved path site. -/
theorem legal {n : ℕ} (sel : (P).Selection) (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (inner : ObstructionTipSquare) (sep : NoSharedPentagon G)
    (pent : PentagonBlocks G) (ctx : TreeContext G K) (clean : NoGoodRun G K) :
    let F := (catalog sel ctx failure.subcubic clean).family
    Oriented F.graph ∧ Subcubic F.graph ∧ supp F.graph ⊆ supp G \ (sites sel ∪ arms sel) := by
  let C := catalog sel ctx failure.subcubic clean
  let F := C.family
  have o := F.oriented legs failure theoremS ends inner girth sep pent ctx clean sel
    (fun m hm ne => selected_pair sel ctx failure.subcubic clean ((ArmZone.mem_keys.1 (C.names m hm).1).resolve_left
      (fun h => ne h.1)))
    (fun m hm => ⟨((mem_sites sel _).1 (C.names m hm).2.1).1,((mem_sites sel _).1 (C.names m hm).2.2).1⟩)
  exact ⟨o,F.subcubic ctx.oriented failure.subcubic o,F.support⟩

end Seven.LegCut
