module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan42

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1819 : Array Nat := (wordBlock 8 60 0xa10be10ba10be10ba10be10ba10be10ba10ba10ba10be10ba10ba10ba100a100e100e1a1a100e1a1e100e1a1e1a1e100a100e100e10be1a1a100a100 ++
      wordBlock 8 60 0xa10be10ba10be10ba10be10ba10ba10ba10be10ba10ba10ba100a100e100e1a1a100e1a1e100e1a1e1a1e100a100e100e10be1a1a100a100a10ba10b ++
      wordBlock 8 8 0xa10ba10ba10be10b).toArray
def d1819 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed .zero (.low 6), .directed (.low 5) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x7b7b7b7b777b77448949899848b944 ++
      wordBlock 2 60 0x7b7b7b777b77448949899848b94477 ++
      wordBlock 2 8 0x777b).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsealpha1betaPlan42
