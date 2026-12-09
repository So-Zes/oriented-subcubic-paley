module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan16

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes364 : Array Nat := (wordBlock 8 60 0xe1c1c10000c1c1c1e1c1e100c1000000e10000000000c100c10000000000c1000000c1000000c100c1c1000000000000c10000000000c100e100 ++
      wordBlock 8 60 0xc10de10dc10dc10d000de10dc10dc10dc10dc10dc10dc10dc10dc10de10dc10dc10dc10dc10dc10dc10dc10dc10dc10dc10dc10dc10dc10d0000c100 ++
      wordBlock 8 60 0xc10dc10f00c1000000000000000000000000c10000000000000000000000000000000000000000000000000000000000000000c10dc10dc10dc10d ++
      wordBlock 8 60 0xa40dc10d000d000d000d000d000d0000000dc10d000d000d000d00e1000d0000c10d000d000d000d000d000d000d00e10000000000c100c10000c600 ++
      wordBlock 8 16 0xdc10d000d000d000dc10d000000e1).toArray
def d364 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 7), .directed .zero (.low 6), .directed (.low 6) .zero, .directed (.low 7) .zero, .different (.low 2) (.low 6), .different (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 3 60 0xa40248a210008000410000400400412000010000408 ++
      wordBlock 3 60 0x4cb4d30cb4d34d34d34d32d34d34d34d34d34d34d3010 ++
      wordBlock 3 60 0x9a8100000000020000000000000000000000004d34d3 ++
      wordBlock 3 60 0xcd30c30c30c00d30c30c10c04c30c30c30c1000082028 ++
      wordBlock 3 16 0xd30c30d3001).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan16
