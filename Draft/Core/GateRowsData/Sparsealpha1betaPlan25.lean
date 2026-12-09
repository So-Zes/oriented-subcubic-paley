module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan25

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1303 : Array Nat := (wordBlock 8 60 0x470000000000000000000000470000004700000000000000000000a10b0000a10b0000a10b0000a10b0000a10b0000a10b0000a10b0000a10b0000 ++
      wordBlock 8 4 0x470000).toArray
def d1303 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 4) .zero, .directed .zero (.high 4), .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x300000303000009090909090909090 ++
      wordBlock 2 4 0x30).toArray.map (fun i => commands[i]!)⟩

def b1303_0 : List Nat := wordBlock 24 60 0x5f48295f480d5e04075e03dd5ce7cd59075a59072258ff5058ff185663f65663e854b4de54b4d05489a854899a541ece541ec051deac51de9e51489c51488e508b61508b534df15e4c6d3c4c6d2e4c5d284c5d1a482d72482d564713b04713784712274711fd46c8a846c8704594fe4594d4429e24429dec42531c4252e43e1c3b3e1c1f3df6b73df69b3d37d03d37b43cad1d3cad013c87993c877d3c79383c791c375d5e375d5034db7f34db55341c7c341c60 ++
      wordBlock 24 40 0xace94aace920acce7eacce54acb6bfacb6b1a85900a858aca33d85a33d5b9dae589dae2e9d63509d63269ca43b9ca42d9c33af9c33a19be5d09bb1349bb10a9af5a09af5769a47df9a47999a225b9a221599cc9b99cc5599639b98eb8398eb3d98a5a1984c29984c1b97db9d97db8f6144755f558f5f5573
theorem h1303_0 : d1303.checked b1303_0=true := by decide +kernel

def b1303_1 : List Nat := wordBlock 24 26 0xc5ccd1c5cc8bc34ab9c34a8fc2de73c2de65c2ce5fc2ce51c28c18c28bfcc1706bc17041bd7092bd703ebb93f5bb93afbb73cdbb7387baecadbaec75b9d093b9d04db27af0b27a9cb0b53fb0b4f9
theorem h1303_1 : d1303.checked b1303_1=true := by decide +kernel

def bad1303 : List Nat := (b1303_0 ++ b1303_1)
theorem ok1303 : d1303.checked bad1303=true :=
  (PointBits.Chart.checked_append _ h1303_0 h1303_1)

end Seven.GateBits.Sparsealpha1betaPlan25
