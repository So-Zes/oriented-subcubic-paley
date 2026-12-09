module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan38

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1333 : Array Nat := (wordBlock 8 60 0xc1e1c100c1e1c100c1e1c10dc1a4c100c1e1c100c1e1c100c100c100c100c100c1e1c100c1e1c100c1e1c10dc1a4c100c1e1c100c1e1c100c100c100 ++
      wordBlock 8 60 0xc10dc10dc10fc1000000c10f000fc10fc10fc10fc10fc10fc10dc10fc10fc10fc10dc10dc10fc1000000c10f000fc10fc10fc10fc10fc10fc100c100 ++
      wordBlock 8 8 0xc10dc10fc10fc10f).toArray
def d1333 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed .zero (.low 6), .different (.low 1) (.high 5), .directed (.low 5) .zero, .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 3 60 0x28828828c2c828828820820828828828c2c8288288208 ++
      wordBlock 3 60 0x30c34800d14d34d34d30d34d30c34800d14d34d34d208 ++
      wordBlock 3 8 0x30d34d).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsealpha1betaRevPlan38
