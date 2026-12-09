module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs250FSound
public import Draft.Core.GateRowsData.Hubs301FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1322

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs301F.chart Hubs250F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5faf2501f0aa08, 0x69afa7cb48fc07, 0x34675a58f213, 0x308782c4b007,
   0x32f921e0b414, 0x5f4f0489141207, 0x68331922c4a818, 0x32c7ebc88e1f,
   0x68d14791e4b420, 0x688f03c8dc280e, 0x67b23461503818, 0x5d494409e4c20d]

def area0 : Nat := 0x8e6cca3020ad091eec000be2cc8384047bb0a6a1833a2ed29328ed29be2a98b262af8a262a70800001080422109328ed29

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3235a9608c0e, 0x69141821b49e26, 0x2f966a30980e, 0x5f0ea67a002810,
   0x67b235a1503810, 0x602f266a510c13, 0x5f4e9261003807, 0x610f275b0c5022,
   0x33191ad4f20e, 0x3325ba30f01c, 0x2a33f1602a0d, 0x32866a34980e]

def area1 : Nat := 0x104053094603820e0ac9a1482108a228000b26800014803826b298c21004a08100440100018c2ba2d8c4731628a3824000

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6910c792204013, 0x62af67926c3807, 0x682f15b9583c07, 0x5d6b23c174400c,
   0x5f4eb6da389814, 0x32c7826c801c, 0x332823c96e1c, 0x33d833c1ce07,
   0x346659e05413, 0x32c7ea186c1f, 0x672f1519e4aa10, 0x658ce3c1303a1c]

def area2 : Nat := 0x4904000508639c064119598a042016d000046467bc00012416d06d434007643000000058c55b10001671250094016c3643

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6831775ac88e0a, 0x661235b9dc4007, 0x67b0578968380a, 0x657115f9388027,
   0x67b162d150940e, 0x6630b5ca443e13]

def area3 : Nat := 0x20800000000000000000000000000000000000000000020085a400005a4200a42100000009694c22200a4210000584

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1322

namespace Seven.GateStar.Bank

theorem r011301250 : AllLabels ⟨0,1,1⟩ ⟨3,0,1⟩ ⟨2,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs301F.fits Hubs250F.fits Hubs011N.sound Hubs301F.sound Hubs250F.sound true 2 Joint.F1322.selected Joint.F1322.complete

end Seven.GateStar.Bank
