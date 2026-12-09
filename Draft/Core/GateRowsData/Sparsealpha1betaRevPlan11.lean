module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan11

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1068 : Array Nat := (wordBlock 8 60 0xa10ba10b00000000a10ba10b000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1068 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 2 60 0x990099000000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1068_0 : List Nat := wordBlock 22 60 0x251340d5f4045e6c114e0c043fc0116d4167b745929d47b8b5a230d0611b419791193e70a6a0c5ae5702352c1b5f64af2492b6725741990af5a42e3b11e4aa53e1f9705b6437839313b350693d520eb4419eda7eac322f90d92801dab60aa70b32d10cdbadf1e4cdc8bbdee32203bcfb2f773abde7d3ded50baf7caf4140be0b9edf8fdba15c42c7180b2129307fb0c22fc20223092ec128d574a3d363524c4d4c4120a094
theorem h1068_0 : d1068.checked b1068_0=true := by decide +kernel

def bad1068 : List Nat := b1068_0
theorem ok1068 : d1068.checked bad1068=true :=
  h1068_0

end Seven.GateBits.Sparsealpha1betaRevPlan11
