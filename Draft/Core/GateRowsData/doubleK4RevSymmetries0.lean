module

public import Draft.Core.GateSymmetryRecord

@[expose] public section

/-! # Actual vertex and port permutations restoring complete G1 rows -/

namespace Seven.GateSheet.doubleK4RevSymmetries0

open GateBits

def rows : List Reorder := [
  ⟨13194,6,13194,true,⟨[0,1,2,3,4,5,6,7],[0,1,2],[0,1,2]⟩⟩,
  ⟨13290,6,13290,true,⟨[0,1,2,3,4,5,6,7],[0,1,2],[0,1,2]⟩⟩]

def codes := rows.map Reorder.word

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem valid : rows.all (fun r => r.valid models[12]!)=true := by decide +kernel

theorem complete : ∀ w ∈ codes, Reordered models[12]! w :=
  fun _ member => reordered valid member

end Seven.GateSheet.doubleK4RevSymmetries0
