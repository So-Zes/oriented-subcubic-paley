module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan45

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes606 : Array Nat := (wordBlock 8 60 0xa10be10be10be10ba10be10be10b000be10be10be10be10be100e10ba100e1c8e1a1e1a1a100e100e100e100e1a1e1a1e1a1e100e100e100e10fe100 ++
      wordBlock 8 60 0xe10be10ba10be10be10b000be10be10be10be10be100e10ba100e1c8e1a1e1a1a100e100e100e100e1a1e1a1e1a1e100e100e100e10fe100a10b0000 ++
      wordBlock 8 8 0xa10b0000a10be10b).toArray
def d606 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero, .directed .zero (.low 5), .different (.low 3) (.high 6), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 3 60 0x74d34d74d34534d34d20d60c2cb6082082cb2c8208288 ++
      wordBlock 3 60 0x34d74d34534d34d20d60c2cb6082082cb2c8208288740 ++
      wordBlock 3 8 0x74074d).toArray.map (fun i => commands[i]!)⟩

end Seven.GateBits.Sparsebeta1betaPlan45
