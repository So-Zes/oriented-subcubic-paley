module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F91

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x610ce4aa28c222, 0x610ee632c8a817, 0x6450e4f200aa11, 0x6552590355065a,
   0x640f66a2007c29, 0x62cf24aa28d245, 0x688fd75a0c8c11, 0x5eca3321285a28,
   0x5d2c3371444011, 0x66715511dc602a, 0x682fd6ab0d0655, 0x6751675a38640e]

def area0 : Nat := 0x10040003f9b00032527302004c967c8477f8518d32f89f00000002103e9b0003b45af9e1a1012682b7fffa65e9b799d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xbf5acce3c9544408, 0x659076e2c90a30, 0x67f3e78a54dc45, 0x674f6671e4c24d,
   0x66d157fa9d1c54, 0x6974089bc8800c, 0x698fa3c9145a22, 0x5d4c851a34a20c,
   0x688f96e2149245, 0x68f1575a9d3677, 0xc91c6bc371548a39, 0x68cfa7929cee28]

def area1 : Nat := 0x4004d3000000000003fa6ee9f50e901bc17f88ea826c94f360000000900f3450000e135d26401c94d14d20046519d2ee43

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x648d463a1c9422, 0x5ecd45e2009430, 0x6970f859b86e11, 0x650ec67289145b,
   0xcb20ec6471d48e22, 0x66719773592c83, 0x69d246728cf253, 0x67f2a719a8802d,
   0x6a4fd631544414, 0x68cf6792f0d411, 0x68ce7512388a0c, 0x65f1b842c0b623]

def area2 : Nat := 0x2342a7c0002689ca225184c37a7c803178d0244358a0004a40602c210002bab4c440a2e085ca3c9267394e46dad

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6a4ff4ea148a16]

def area3 : Nat := 0x9000000000000000424200042010800000010000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F91

namespace Seven.GateStar.Bank

theorem r001041154 : AllLabels ⟨0,0,1⟩ ⟨0,4,1⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs041F.fits Hubs154F.fits Hubs001N.sound Hubs041F.sound Hubs154F.sound true 1 Joint.F91.selected Joint.F91.complete

end Seven.GateStar.Bank
