module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs304FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1996

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs304F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x32e82bd1668a, 0x658f57633c9410, 0x604ec49924400d, 0x60af45da2c921c,
   0x64ca6491242608, 0x658f575a80f41e, 0x667057a2ec8e08, 0x5f2ec411e48e08,
   0x5f493469248020, 0x64abb3d0782e0b, 0x606eb5d9e4be08, 0xc05e887248802611]

def area0 : Nat := 0x8960000208852c29c93db1290f7eedec77c6fec000bbfaf7e9088000000009400008d2375c0940250195b7dc8d6b3d89d7

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65d25761e8bc0e, 0x64aec3b954400e, 0x3467a2e0f408, 0x5eae84f2488a20,
   0x64abb248783811, 0x658ec481444010, 0x60abb491f09a0b, 0x5e4cc4a2389210,
   0x650eb491548220, 0x606af511acb220, 0x2d4499f4b208, 0x64d0b68a088030]

def area1 : Nat := 0x109a4028000c36809810110da1012098510509a0000000086277b00001084004120196100104220034864338

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x62eec49a488020, 0x64d13672409210, 0x67d0859a38b210, 0x65d2575ac8f420,
   0x6830579aed6628, 0x69af3499188208, 0x65d057a2bc300b, 0x5d8c3411246c10,
   0x5f6ec60204820c, 0xcee4a792b9404014, 0x326799e8a210, 0x65b256da38aa20]

def area2 : Nat := 0x2030000224900029340482010092200184c20310482278000100400014500001433ccf142651c9658509a1240001004

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x67d25519a4b22e, 0x68d25692ecf424, 0x65cec491342e0e, 0x69d2573b489220,
   0x5eaf4241106c20, 0x65b0559964600f, 0x65d03599e8501e, 0x67cfe579645c13,
   0x69ccc491949220, 0x61aec652488208, 0x64ce9532486c08, 0x602ee519ac9220]

def area3 : Nat := 0x8220000402292020821888402088208000082280080000000c1c000236400005359c4c101880e2410c06c1e

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xbdddc93409101007, 0xbe1e682208d81208]

def area4 : Nat := 0x81040000000000000000000040000000000000000000020410000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1996

namespace Seven.GateStar.Bank

theorem r014304544 : AllLabels ⟨0,1,4⟩ ⟨3,0,4⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs304F.fits Hubs544F.fits Hubs014N.sound Hubs304F.sound Hubs544F.sound false 2 Joint.F1996.selected Joint.F1996.complete

end Seven.GateStar.Bank
