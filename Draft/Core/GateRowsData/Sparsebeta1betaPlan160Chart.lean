module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan160

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2956 : Array Nat := (wordBlock 8 60 0xc30000c3c30000c3c3000000c30000e3000000c3c30000e3e30000c3c30000c3c30000c3c300c3e3e3c342e3c30000e3c3c300c3c3c300c3c3c300 ++
      wordBlock 8 60 0xc3c32d2dc3c32d2dc3c32d2dc3c32d2dc3e32d2dc3c32d2dc3c32d2dc3c32d2dc3c32d2de3e32d00c3c32d2de3c32d2dc3c32d2dc3c32d2de3c30000 ++
      wordBlock 8 60 0x2d2dc300000000002d2d00000000000000000000000000000000c3c3000000000000ec000000000000000000c3c32d2dc3c32d2d ++
      wordBlock 8 60 0xc3002d2dc3c32d2d0000002dc3002d0000000000000000000000000000002d2d0000002dc300002d0000000000002d00000000002d00000000000000 ++
      wordBlock 8 16 0x2d2d00002d2d00002d0000002d00).toArray
def d2956 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.low 1) (.low 7), .different .zero (.low 2), .directed (.low 6) (.low 1), .different (.low 5) (.low 7)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 3 60 0x4024024004040024048024024024148b440448248248 ++
      wordBlock 3 60 0x2642642642642a42642642642644a0264464264264440 ++
      wordBlock 3 60 0x908000900000000000009000028000000264264 ++
      wordBlock 3 60 0x224264004220000000000024004204000020000800000 ++
      wordBlock 3 16 0x24024020020).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan160
