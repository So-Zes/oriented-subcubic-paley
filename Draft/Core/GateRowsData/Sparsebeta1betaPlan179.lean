module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan179

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3027 : Array Nat := (wordBlock 8 60 0xa38109810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0x81818181 ++
      wordBlock 8 8 0x0).toArray
def d3027 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0xd90000000000000000000000 ++
      wordBlock 2 60 0x55 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b3027_0 : List Nat := wordBlock 24 48 0xd4069cd3fef4d2efecd2e844c266c7c25d97c1db6fc1d23fbb5bbebb5726b9b9b6b9b51e79c11a79b97279b4f379b05b78aa6a78a2c2788af67881c67812eb780e5377ff9e77f66e610dd86106305ee0785ed8d04f75c84f71f44e5f184e5b4446ac6e46a7d6462116461c7e36425b363dc335b70335b26b2ea2042e9e302d8b542d87801f66b21f5f0a1d39521d31aa
theorem h3027_0 : d3027.checked b3027_0=true := by decide +kernel

def bad3027 : List Nat := b3027_0
theorem ok3027 : d3027.checked bad3027=true :=
  h3027_0

end Seven.GateBits.Sparsebeta1betaPlan179
