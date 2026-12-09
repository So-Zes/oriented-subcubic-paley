module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs403FSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1417

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs403F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd3628bf3b95c9a0f, 0xce654db348dc3a1c, 0xb6d6c883797c5a0f, 0xd358ea850a80fa09,
   0x1a2439e6d7349503814, 0x1a6bddd2e563a81022f, 0xcf212b458a18be26, 0xd3616ee501f4d21e,
   0xc3de0c7501345c12, 0xcc23d1080349742f, 0xce600f2779344c22, 0xd3612db6d1a4be2f]

def area0 : Nat := 0x4534000000093f0001429fdbc000000000050a4000dcbc13405148680da0e1f000386dd0b4000202c00015bc0001da0868

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xce63d0b7ba790c53, 0xcc661216dad10c1b, 0x1994be16e25fa80b00e, 0x19cbedb697431a43a1c,
   0xca5daa2268b84c04, 0xd125b2481b9d407b, 0xbd9dace5f99c881f, 0xd11ced25f1ecb03b,
   0xc51b2672a8dc5e09, 0xbddd0cb4f23cae4d, 0xc01b6b6300e04414, 0xcc9beb45121cbe26]

def area1 : Nat := 0x800c000000165100009fa11440004bc445125a800000020038004000000116805a0250824c00000000000940000824d168

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc65b69a478dc1e05, 0xc2ddaa13397c3c0e, 0xca57e7c298902406, 0xce60ef05e2d8f050,
   0xcd64f166da80be3f, 0xd3628fb67329221d, 0x19cca616ed642fc2404, 0x19d43a00e964a0cd24d,
   0x19dbcda4a02c14c3c17, 0x1a6c4dd2d15fa04f834, 0x19e4be28d55d1f0b44a, 0x1a136d4ea22f8a4360a]

def area2 : Nat := 0x94400000000800aa2005029000000000008ae40000291ed90000000000000000000920900000000000000000004110082

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x672c75f9f49a0b, 0xc6228fc5f99cae1d, 0xca57e6f2587c2406, 0xd1261066ea18c01b,
   0xc2600db5aa20b82f, 0xce5eee867a789a1b, 0xd1e3ea2378f44c0b, 0xd11fed75b1cc360f,
   0xd4624c2481a4ac1b, 0xd3672c750230ce1e, 0xd1e04e85f9ec1e07, 0xcc213046dae8be2f]

def area3 : Nat := 0x645400000028230000238e5dc00000028230000000655c00019a280809a010000001202400000000010020008000002668

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xce632dd5f8dc3a0d, 0xcf612ba349305e0b, 0xc1dbaa850218b61e, 0xd2e00ef6aabcf04c,
   0xcca24d94815c9a29, 0x18a36d6c863b9ccbe0f, 0x19dbb9ccdb50218be1e, 0x196c1dde89379acba48,
   0x19e4860ef150234f853, 0x19cc85e2e95d2c0dc5a, 0x1a242e00b444180360c]

def area4 : Nat := 0x10000000000000000000000000000000000100000000004c144000000208f021840000000008034000c35c0002108095

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨4,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨4,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1417

namespace Seven.GateStar.Bank

theorem r011403511 : AllLabels ⟨0,1,1⟩ ⟨4,0,3⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs403F.fits Hubs511F.fits Hubs011N.sound Hubs403F.sound Hubs511F.sound false 2 Joint.F1417.selected Joint.F1417.complete

end Seven.GateStar.Bank
