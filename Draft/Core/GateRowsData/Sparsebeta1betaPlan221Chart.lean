module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan221

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3250 : Array Nat := (wordBlock 8 60 0x81c381c30000000000000000000000000000000000000000810981c381c381c381e381c381e381c3a100000000000000a100000000000000 ++
      wordBlock 8 60 0xc3c32d2dc3c32d09c3c32d2dc3c32d2dc3c32d2dc3a10ba1e3e32d2da1c3a12de3e32d2d81c38109c3c32d2dc3c32d2dc3c32d2da181a18181e381c3 ++
      wordBlock 8 60 0x81098109000081c381098109810981c300000000000000000000000000000000c3c32d2d00c30009 ++
      wordBlock 8 60 0x810981c381090000810981c381090000a181000000000000000000000000000000000000000000000000 ++
      wordBlock 8 16 0x8109000000e3).toArray
def d3250 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed .zero (.low 4), .directed (.low 1) (.low 7), .directed (.low 4) .zero, .directed (.low 6) (.low 1), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 3 60 0x69a00000000000000075a69a71a71a200000200000 ++
      wordBlock 3 60 0x4b64b54b64b64b647993628e93669d4b64b64b62cb71a ++
      wordBlock 3 60 0x75d01a75d75a0000000000004b6085 ++
      wordBlock 3 60 0x1d69d01d69d00b000000000000000000 ++
      wordBlock 3 16 0x1d004).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan221
