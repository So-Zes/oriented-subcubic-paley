module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan227

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3276 : Array Nat := (wordBlock 8 60 0x81e381c381e381c30000000000000000000000000000000081e3810981e300008109810981098109a1000000000000008100810000000000 ++
      wordBlock 8 60 0xc3c30b0981c3812d81818181c3000900c3c32d2dc3c32d2d81c3810981098109a109a109a109a109a181a18181818181a100a100a100a10000000000 ++
      wordBlock 8 60 0x810981c38109810981098109810981090000000000000000000000000000000081c3810981c38109 ++
      wordBlock 8 60 0x81c381e381098109810981098109810900000000000000000000000081008100000000000000000000000000 ++
      wordBlock 8 16 0xe3000000e3).toArray
def d3276 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed .zero (.low 5), .directed (.low 4) .zero, .directed (.low 1) (.low 7), .directed (.low 1) (.low 6), .directed (.low 6) (.low 1), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 3 60 0x30d30d00000000000030b3002cb2cb400000208000 ++
      wordBlock 3 60 0xb7b34e249a18b76b7634b2cb4d34d3451249410410000 ++
      wordBlock 3 60 0x2cd2cb2cb2cb00000000000034b34b ++
      wordBlock 3 60 0x34c2cb2cb2cb000000000208000000000 ++
      wordBlock 3 16 0x4004).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan227
