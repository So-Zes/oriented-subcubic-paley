module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan247

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3658 : Array Nat := (wordBlock 8 60 0xe3a32b2be3e32b2be3e32b2be3e32b2be3a32b2be3e3002b00a3002be3002b2be3a32b2be3e32b2be3e32b2be3e32b2be3a32b2be3e3002b00a3002b ++
      wordBlock 8 60 0x2b2b00002b2b00a32b2b2fad2b2ba3a32b2bca002b2b00a32b2b00002b2b00002b2b00002b2b00a32b2b2fad2b2ba3a32b2bca002b2be3002b2b ++
      wordBlock 8 8 0xa32b2b00002b2b).toArray
def d3658 : Chart :=
  let commands : Array Action := #[.directed (.high 5) (.low 1), .empty, .directed (.low 1) (.high 5), .directed (.low 1) (.low 6), .different (.low 4) (.low 5), .directed (.low 5) (.high 5), .directed (.low 6) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 3 60 0x6806c06c06c06806c82886406806c06c06c06806c8288 ++
      wordBlock 3 60 0x240240280d40480840280240240240280d40480840640 ++
      wordBlock 3 8 0x280240).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan247
