module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs124FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F131

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x657007c3c0ee14, 0x5e2bf522289813, 0x6ab19671c4c845, 0x62a99461605e23,
   0xce62cf14a8a42206, 0x67ef65c2a4a213, 0x5f0e23c9604c21, 0x199471ccb7419a8c851,
   0x69b486e244b41f, 0x651016ca0caa07, 0xbf5e0a4178884214, 0x602f073a508a2f]

def area0 : Nat := 0x948494e321c029196c58e2120e7f12bc508143cd6c37bedbb020000027a45bf12407ed0c04de91fb419927203c5062c19f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x688f95391c160a, 0x638d45aa34ea18, 0x646dd63ad47c13, 0x68f004a238280f,
   0x610e7572906a2f, 0xcc9bab7439140a02, 0x61701751f0c20d, 0x6a91c551d47c21,
   0x650ce519604203, 0xd561099461388a07, 0x667207130d704a, 0x67af6789d43e0c]

def area1 : Nat := 0x648c870490590000000116d05c604005b2026c5870658d03121e2df00080002bac086620f0cb82948a32bbf09f400e6d7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x65508792dcf83e, 0xce9fae7622650632, 0x656e74d9e04c15, 0x640e36eaa4500d,
   0x5e4993c0f0360a, 0x6a51b69274c638, 0x67b0671a1cce0d, 0x69d3f842e11a3c,
   0x65f1c71b815c8c, 0x6ab5471a54f83e, 0x6753289ba91a06, 0x6a8e75720c1406]

def area2 : Nat := 0x20a0200e1fcc23cf58000000b145a49c217027821c6858a20067c00112108220c640001a6040532b86391ce04641a7850d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x62cf1551d46e0d, 0x642d45a9f07805, 0xbc1448a230f0440c]

def area3 : Nat := 0x44410000000000000001040400000508000000000000000000840000010020040040008000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F131

namespace Seven.GateStar.Bank

theorem r001044124 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs044F.fits Hubs124F.fits Hubs001N.sound Hubs044F.sound Hubs124F.sound true 2 Joint.F131.selected Joint.F131.complete

end Seven.GateStar.Bank
