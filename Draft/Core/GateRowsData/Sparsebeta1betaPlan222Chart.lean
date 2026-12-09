module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan222

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3252 : Array Nat := (wordBlock 8 60 0xc300c381e3000081e300000000000000000000000000000000000081e3810981e3810981e3810981098109a181a100a181a1810000000000000000 ++
      wordBlock 8 60 0xc3c32d09c3c32d09c3c32d2dc3c30b2dc3000b00c3000b00e3e30000a1e3a109e3e32d0900090009c3c32d0ba181a181a100a100a100a10000c300a1 ++
      wordBlock 8 60 0x81c3000081c3810981c38109810900000000000000000000000000000000c3c32d2dc3c32d09 ++
      wordBlock 8 60 0x8109000081098109810981c3810900000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 16 0x81c3810900c38109).toArray
def d3252 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed .zero (.low 5), .directed (.low 4) .zero, .directed (.low 1) (.low 7), .directed (.low 1) (.low 6), .directed (.low 5) .zero, .directed (.low 6) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 3 60 0x14530030000000000000030b30b30b2cb450451000000 ++
      wordBlock 3 60 0xb7bb7bb7fb77a30a3090051393b0c3b7e451410410142 ++
      wordBlock 3 60 0xd00d2cd2cb000000000000b7fb7b ++
      wordBlock 3 60 0xb00b2cb34b000000000000000000000 ++
      wordBlock 3 16 0x34b14b).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan222
