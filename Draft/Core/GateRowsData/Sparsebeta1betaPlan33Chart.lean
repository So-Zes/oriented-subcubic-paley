module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan33

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes444 : Array Nat := (wordBlock 8 60 0xa10be10ba10ba10ba10ba10be10be10be10ba10ba10ba10ba10ba10ba10be10ba10be10ba10ba10ba10ba10be10be10be10ba10ba10ba10ba10ba10b ++
      wordBlock 8 60 0xb000b000b000ba10ba10b000b000ba10b000ba10b000b000ba10b000bad0b000b000b000b000ba10ba10b000b000ba10b000ba10b000ba10be10b ++
      wordBlock 8 8 0xba10b000bad0b).toArray
def d444 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .directed .zero (.high 5), .directed .zero (.low 6), .empty, .directed (.low 5) (.high 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 3 60 0x210208208410408208208210210208208410408208208 ++
      wordBlock 3 60 0x618618208618218218608620618618208618218218210 ++
      wordBlock 3 8 0x608620).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan33
