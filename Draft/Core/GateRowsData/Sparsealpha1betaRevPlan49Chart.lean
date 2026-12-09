module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan49

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1819 : Array Nat := (wordBlock 8 60 0xc10da10d000d000b000dc10dc10d000dc10d000b0b0d000d000b000ba10ba10ba10da10ba10ba10ba10da10ba10da10ba10da10ba10da10ba10ba10b ++
      wordBlock 8 60 0xd000b000dc10dc10d000dc10d000b0b0d000d000b000ba10ba10ba10da10ba10ba10ba10da10ba10da10ba10da10ba10da10ba10ba10b000b000b ++
      wordBlock 8 8 0xb000bc10da10d).toArray
def d1819 : Chart :=
  let commands : Array Action := #[.directed (.low 5) .zero, .directed .zero (.low 5), .directed (.high 6) .zero, .empty, .directed .zero (.high 6)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 3 60 0x88a6986a289a89809a618208288208288288288288208 ++
      wordBlock 3 60 0x6986a289a89809a618208288208288288288288208618 ++
      wordBlock 3 8 0x61888a).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsealpha1betaRevPlan49
