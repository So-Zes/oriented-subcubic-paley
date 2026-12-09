module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan31

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1333 : Array Nat := (wordBlock 8 60 0xe10be10be10be100e10b0000000be10ba10ba10be10be10be10ba10be10be10be10be10be10be100e10b0000000be10ba10ba10be10be10be10ba10b ++
      wordBlock 8 60 0xba10b000bc40ba10ba10b000bad0b000ba10b000b000b000b000b000b0f0b000ba10b000bc40ba10ba10b000bad0b000ba10b000b000be10be10b ++
      wordBlock 8 8 0xb000b000b0f0b).toArray
def d1333 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .directed .zero (.high 5), .directed .zero (.low 6), .empty, .directed (.low 5) (.high 5), .different (.low 1) (.low 5), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 3 60 0x41041341b61020841040841041041341b610208410408 ++
      wordBlock 3 60 0x608628208620608618618630608628208620608618410 ++
      wordBlock 3 8 0x618630).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsealpha1betaPlan31
