module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan16

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1093 : Array Nat := (wordBlock 8 60 0xc100e1000000e100c100e1c1c100c100c100c1c1c100e100e1c1c1c1c100c100c100c100c1000000c100c100c100c100c1c1c100c100e100e144c100 ++
      wordBlock 8 60 0xc10dc10dc10de10dc10dc10dc10dc10dc10dc10de10dc10dc10dc10dc10dc10dc10dc10dc10dc10dc10de10dc10dc10dc10dc10de100c10de1000000 ++
      wordBlock 8 60 0xe6000000000000000000000d0000c10000000000000000000000000d0000000000000000000000000000000d0000c10000c10dc10dc10dc10d ++
      wordBlock 8 60 0xd000000000000000dc10d000d000d000d000d0000000d000dc10d0000000d0000000d0000000000000000000d000000000000000000000d000dc1 ++
      wordBlock 8 16 0xdc10d00000000000dc10d0000c100).toArray
def d1093 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .different (.low 1) (.low 2), .directed .zero (.low 7), .directed (.low 6) .zero, .different (.low 2) (.low 7)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 3 60 0x218018219208209218649208208200208208248218688 ++
      wordBlock 3 60 0x30c31c30c30c30c70c30c30c30c30c31c30c30c60c600 ++
      wordBlock 3 60 0x500000002004000000002000000000002004030c30c ++
      wordBlock 3 60 0x10000010c10410400410c004004000000100000000821 ++
      wordBlock 3 16 0x10c00010c008).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsealpha1betaPlan16
