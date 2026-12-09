module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan28

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1116 : Array Nat := (wordBlock 8 60 0x65000000650000a1650000a1650000a10ba165a10ba1650000000000000000000000000000000000000000000000000000a1000000a100 ++
      wordBlock 8 4 0x0).toArray
def d1116 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 2) (.low 2), .directed (.low 4) .zero]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0x2020606076760000000000000404 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1116_0 : List Nat := wordBlock 22 60 0x662a519954c69d9659a00465ce459b5746e5fa5c2dd17137e5c58b16d0595c63693c57d0edec93f27f4f40d43f554501fbd93412e3aefc9fd75278ab4aa3ce2a59777694e1da53b7a43dde90fd796d11e5b49b72862e1d8cb9a1aee8273be3123078ccbea27311fb4c65cd315610c6b2931f6d8c7333318c7ccfc0a34d127cff4b33c903d591436a8c7dacdff5da38daf8df6889fe04c13790c3e0ccb383de4e3494f7fd94 ++
      wordBlock 22 24 0x8b92045c8921b6840ebf4075f841a221422fdd08c1549905527675504be542d014aeb412bafd5970455d844599b256265c59c605686f15e69d16c83c5b212d7b6c8
theorem h1116_0 : d1116.checked b1116_0=true := by decide +kernel

def bad1116 : List Nat := b1116_0
theorem ok1116 : d1116.checked bad1116=true :=
  h1116_0

end Seven.GateBits.Sparsealpha1betaRevPlan28
