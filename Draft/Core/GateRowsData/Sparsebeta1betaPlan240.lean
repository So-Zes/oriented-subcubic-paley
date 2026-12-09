module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan240

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3456 : Array Nat := (wordBlock 8 60 0xa1000000a1000000a1000000a100a1c3a147a1c3a147a1c3a147a1c3a147a1000000a1000000a1000000a1000000 ++
      wordBlock 8 4 0x0).toArray
def d3456 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 3), .directed (.low 2) (.high 2), .directed (.low 1) (.low 4)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x40404047676767640404040 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b3456_0 : List Nat := wordBlock 24 60 0x9a2fc19a2d759a07c997bcb597a11a976626974459971bed96f3f5965fc6961524950e8893015092ff04908e448fed7c8feb078f32128f314e8e2ab28db9b58c1d7a89449a890a188909a684a2a783e85982b28781db218062a47f5d907f5c087d73c67d4ed07a8b607a3c427a3afc782f34774738743b1c7334807278f66ff8bd6e6dd66bde4d6b42d26aa9c2691af768ca93686ba3676a4a672f56667f2e65de6653da3843a54b3af77604dd6a0304f601858b ++
      wordBlock 24 40 0xba4712ba46f4b9a690b93f94b8cf89b7e78db66718b62c24b3ae88b1a151b1a0fdb09912ac7ea2abeae1abe327ab9f64a88953a88944a7dfc1a71f83a67ebba5c36ca34478a3443ca28ce2a23c7ea1dd8ea15ba0a1357c9f6b809e47e29d8e929d8dce9d43959d1b9d9c87329c3cf99c16899c15019a79fa
theorem h3456_0 : d3456.checked b3456_0=true := by decide +kernel

def b3456_1 : List Nat := wordBlock 24 8 0xc5430cc54264c337eac2314ec175e4c17558bd5a9fbb4d67
theorem h3456_1 : d3456.checked b3456_1=true := by decide +kernel

def bad3456 : List Nat := (b3456_0 ++ b3456_1)
theorem ok3456 : d3456.checked bad3456=true :=
  (PointBits.Chart.checked_append _ h3456_0 h3456_1)

end Seven.GateBits.Sparsebeta1betaPlan240
