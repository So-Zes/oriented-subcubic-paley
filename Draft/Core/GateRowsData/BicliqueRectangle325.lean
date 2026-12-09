module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs223FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F325

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs134F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e5549cc7604, 0x31c729d87a02, 0x3523b0f07601, 0x2f673208e83d,
   0x68d065e0f42002, 0x3508dc61cc02, 0x351a5b8d586f, 0x353732a8e602,
   0x2ad551cc7a02, 0x347792a47404, 0x350541d07a02, 0x347571cc7a02]

def area0 : Nat := 0x4916bb563e10a12cc5dd3eae6bb070ed2316dd0d34434080069038c463e08a024c08f0faa29b463e10916d81ce46b4088

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a31a87ab0dc05, 0x31872aac7602, 0x3205694c7a04, 0x32b72aa0e83a,
   0x31e8cb987a01, 0x3568c2a07a04, 0x33d8f3952a92, 0x6a0e6539a40a01,
   0x6a34e92c58ec17, 0x356a9c695a3b, 0x31a72ab0ec39, 0x35070aa5503b]

def area1 : Nat := 0x24181289434609849ee53342610d88600200000f59308e52c02e24a21250dc7169c7b09ca48b20000ce710e4f2914a0196

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3527f9d0aa01, 0x31c70a9cf202, 0x31a569d47a01, 0x2e23a16c7a24,
   0x3488c3c15065, 0x665227328c1001, 0x5b476310e84610, 0x3558f2b0ec3b,
   0x318551cc0c04, 0x3535c1ccdc01, 0x33f8f399aa02, 0x31a729d4e63b]

def area2 : Nat := 0x525400040144a6102dc032250001310c08710f40004255003b08d4bb86c40842a392412da05b40000a480411049a6ec090

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x35070aa90a3b, 0x3398d3297c3d, 0x5eca8411d0c221, 0x696ad490f40c04,
   0x6a71e56994a632]

def area3 : Nat := 0x8060028c044228900c0001040000c04463a000000000020000210002000084030046940100000100004000000000000487

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F325

namespace Seven.GateStar.Bank

theorem r001134223 : AllLabels ⟨0,0,1⟩ ⟨1,3,4⟩ ⟨2,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs134F.fits Hubs223F.fits Hubs001N.sound Hubs134F.sound Hubs223F.sound true 2 Joint.F325.selected Joint.F325.complete

end Seven.GateStar.Bank
