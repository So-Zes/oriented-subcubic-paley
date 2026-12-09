module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan32

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1303 : Array Nat := (wordBlock 8 60 0xc10d0000c10d0000c10d0000c10d0000c10d0000c10d0000c10d00000000000000000000c1000000c10000000000000000000000c1000000c100 ++
      wordBlock 8 4 0xc10d).toArray
def d1303 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.mark,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x60606060606060000040400000404 ++
      wordBlock 2 4 0x6).toArray.map (fun i => commands[i]!)⟩

def b1303_0 : List Nat := wordBlock 24 60 0x6dbff96dbe0f6ecb2d6ecc5377270f75ae9275ad6c75c95e75c838790e32790e947d86be7d84727f863e7f86a07a72ea7a709e7ceb527ce9068105c28103767f1eb97f1f1b82982285ce6085cc1485f13685eeea86634a86640e8dc9e48dc8be8ec0438ec16988a8d888a7b28af58c8af6b28a685a8a67348c75928c746c94327794308d953913953729935362935426966feb966e01904843904659916e0a916ece660934660996696c7f696da5678792678856 ++
      wordBlock 24 40 0x20d9c420daea20f49020f5b621daf921db5b2488a22488402b679d2b6615033cee033e14054a26054b4c03659f0366010679730679d50181be0296ca0297f0008992008ab805c24f05c43906c8eb06cad501d81b01da0504e4b700d17f00d369030065051a69051acb00fff901005b6e64476d9fd16d9de7
theorem h1303_0 : d1303.checked b1303_0=true := by decide +kernel

def b1303_1 : List Nat := wordBlock 22 26 0x2775249dc85350874d40952103fc8416121444c85175290f10a44884a832d29f4348e7712397a41b3a506ed342344508efb52134d4865b56d00d5b33f784259e10348d694e3598f
theorem h1303_1 : d1303.checked b1303_1=true := by decide +kernel

def bad1303 : List Nat := (b1303_0 ++ b1303_1)
theorem ok1303 : d1303.checked bad1303=true :=
  (PointBits.Chart.checked_append _ h1303_0 h1303_1)

end Seven.GateBits.Sparsealpha1betaRevPlan32
