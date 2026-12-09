module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan21

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1093 : Array Nat := (wordBlock 8 60 0xc1000000c1000000c1e1c100c1000000c100c100c100c100c1e1c100000000000000c10000e10000c1e1c10000000000c1e1c100 ++
      wordBlock 8 60 0xc1000000000000000000000000e10000c100000000000000000000e60000000dc100c100000000000000000000c100 ++
      wordBlock 8 60 0xc10fc10dc10dc10dc10dc10dc10dc10dc10dc10dc10dc10fc10dc10dc10dc10dc10dc10dc10fc10dc10dc10dc10dc10dc10dc10d00000d0000c10000 ++
      wordBlock 8 60 0xd000d0000000d000d000d000d000de10de10f000f000de10d000d000d000de10f000d00c1000000c1000d000000c1c10d000fc10dc10dc10dc10d ++
      wordBlock 8 16 0xd440f000f000d000de10d000d000d).toArray
def d1093 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed .zero (.low 7), .directed (.low 6) .zero, .different (.low 2) (.low 7), .directed (.low 7) .zero, .different (.low 1) (.low 2)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 3 60 0x200200288200208208288000008080288000288 ++
      wordBlock 3 60 0x40000000010040000000800641000000008 ++
      wordBlock 3 60 0x34b2cb2cb2cb2cb2cd2cb2cb2cb34b2cb2cb2cb018040 ++
      wordBlock 3 60 0xc30030c30c34d51434c30c35430400430012c52cb2cb ++
      wordBlock 3 16 0xf51430d30c3).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsealpha1betaRevPlan21
