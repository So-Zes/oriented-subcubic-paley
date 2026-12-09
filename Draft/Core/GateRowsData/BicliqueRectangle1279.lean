module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs132FSound
public import Draft.Core.GateRowsData.Hubs203FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1279

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs203F.chart Hubs132F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a1224de60, 0x171b7d4c71, 0x185a84c03c, 0x1572686827,
   0x19cc091024, 0x188b691265, 0x17e38dbe2e, 0x1892a94c3e,
   0x19ca68d016, 0x1aad2dbe70, 0x16da99165f, 0x1649386e2c]

def area0 : Nat := 0xffdfbfcffffb9afbfed1dbebe7408d1a60201fb7ffeffffff0000000000007fef8fcfeffffffffdf7f7eff2e1c2922254bff8fb7fb9eaf80d9b000c18b3ffdf6e7b3f7fffbe3f3fbfffff8fbfeffeaa7affffdffffbe5e7e3a55ffc36fefbf667ffb9f0e3cede2807ff7bffff778e5a342a55abc17befbf777ff79fefffffeacc80000000000027408d1a60201af1e3d7ad5e3bfffcf9ffffedffbedddc7e7e7fbfffffab336befbf667fe3

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1509807829, 0x1aac318286, 0x1a6d1e226f, 0x1a5409b6c1,
   0x1aa2a53460, 0x1a237d421a, 0x17e37d0e38, 0x19acb22c68,
   0x18136d0c5e, 0x1a2a80c02e, 0x187b293417, 0x19d2447816]

def area1 : Nat := 0x6ffdf7ffddbfa372285b800a6480002044901a5c0010e24a0062450b00004b77ab9fbd6af45cf37363c6be0000000000009200008112400000000000001bfd5dffff7feddeae7ef5abd5f3cdcdcf1bfa77af9fb848e7375eeffaa7bc91a3468c1210ffdfbbffffef7faf4c46fbff9b9726013976ddffd71ffdbfefad80085dfdb13264c003264a7c58e3e6cf9db430010ba7a66edcb870edcb34780003868d3eb668f1f7f6ddfbf77fddbde

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a94d2381a, 0x17037cbc27, 0x188c054465, 0x18e445beaa]

def area2 : Nat := 0x2adf8f7e147ae000000000000207801a0408b010340040a20089fa06a1532c40f0034081168b1e3c7851e0800000000000081e00681022c040d00102880ab7e3df851eb8000000000000000000000000000000000000899322c880260000000000000000000000000000000000000899322c8802600000000000000000000000000000000000000000000000000000000000002264c8b220098000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨2,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨2,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1279

namespace Seven.GateStar.Bank

theorem r011203132 : AllLabels ⟨0,1,1⟩ ⟨2,0,3⟩ ⟨1,3,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs203F.fits Hubs132F.fits Hubs011N.sound Hubs203F.sound Hubs132F.sound false 2 Joint.F1279.selected Joint.F1279.complete

end Seven.GateStar.Bank
