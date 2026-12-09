module

public import Draft.Core.GateSymmetryRecord

@[expose] public section

/-! # Actual vertex and port permutations restoring complete G1 rows -/

namespace Seven.GateSheet.prism1RevSymmetries0

open GateBits

def rows : List Reorder := [
  ⟨1626,5,1626,true,⟨[0,1,2,3,4,5],[0,1,2],[0,1,2]⟩⟩,
  ⟨4878,5,4878,true,⟨[0,1,2,3,4,5],[0,1,2],[0,1,2]⟩⟩,
  ⟨13178,5,13178,true,⟨[0,1,2,3,4,5],[0,1,2],[0,1,2]⟩⟩]

def codes := rows.map Reorder.word

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem valid : rows.all (fun r => r.valid models[11]!)=true := by decide +kernel

theorem complete : ∀ w ∈ codes, Reordered models[11]! w :=
  fun _ member => reordered valid member

end Seven.GateSheet.prism1RevSymmetries0
