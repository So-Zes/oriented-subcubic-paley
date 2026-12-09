module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan13

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1074 : Array Nat := (wordBlock 8 60 0x650000006500000065a165a165a165a165a165a10ba165a10b0000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x65).toArray
def d1074 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0x30303bbbbb9b90000000000000000 ++
      wordBlock 2 4 0x3).toArray.map (fun i => commands[i]!)⟩

def b1074_0 : List Nat := wordBlock 22 60 0x29acccbe5c130c3c4c3589351b00d4e68389fd4c87ac3231101e271045bc41b79c456931155b445788115ee447bb251f1154db9a137300514ab544ed95153e54568160d7558338960e9b583d7d620105884157d4e21f607c7d94521a28888088e205f792c0f263b3394f7c25403ca02d52a99c7ca2d1f28e57ca3f7f292efd891b3625f4d8b05362d9cdfcec37f474dfde137f848ad9662b6a30aebf32bb3a0b110eec4be3 ++
      wordBlock 22 6 0x1c5ab07acb11ec21466c7119baf4a675f
theorem h1074_0 : d1074.checked b1074_0=true := by decide +kernel

def bad1074 : List Nat := b1074_0
theorem ok1074 : d1074.checked bad1074=true :=
  h1074_0

end Seven.GateBits.Sparsealpha1betaRevPlan13
