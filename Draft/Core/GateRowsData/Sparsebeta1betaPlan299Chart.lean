module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan299

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes5116 : Array Nat := (wordBlock 8 60 0xa3a32b2ba3a32b2ba3a32b2ba3e32b2be3a32b2be3e32b2be3a32b2ba3e300a3e3a30000a3e3002be3a30000a3e30000e3e3a300e3e3a3a3e3a3a300 ++
      wordBlock 8 60 0xa3a32b2ba3a32b2ba3e32b2be3a32b2be3e32b2be3a32b2ba3e300a3e3a30000a3e3002be3a30000a3e30000e3e3a300e3e3a3a3e3a3a300a3a32b2b ++
      wordBlock 8 8 0xa3a32b2ba3a32b2b).toArray
def d5116 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.low 1) (.low 6), .directed (.low 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x5f5f5f6f9faf9f6190639060a4a594 ++
      wordBlock 2 60 0x5f5f6f9faf9f6190639060a4a5945f ++
      wordBlock 2 8 0x5f5f).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan299
