module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs310FSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1624

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs310F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨98,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e6569d07a09, 0x3538d3b55875, 0x3518f2b03209, 0x3507e2b47425,
   0x3528f384e830, 0x18c399583a, 0x349883955076, 0x3518d3cd5a3e,
   0x30a6c0e8420b, 0x31e8c3815876, 0x1a8b8ce83d, 0x31e4fa30e802]

def area0 : Nat := 0x3fff0003ffffdd4000fb2c000bf8c000ff7febb00038010651bf5900fff7fefc194e004000ffbe820efabb65a08388b0003bebe18bedbbaec000f904194fff4000bff6f7100000000653feba083ffffdd41943900194ff7c000ff5fbef06538010652feb900dfd7fffe9b4f90f5976fff443ff5ffbf0653843965ffffa083653fdc69b4022a597ff5fc631847fbf0003e414657fffd10fff7fdd68200003597ffafc637fdff75

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3558d398e661, 0x3273b12c5604, 0x3537f2d55074, 0x31e70ab52e33,
   0x31e6a1d87a20, 0x35079ba4f63d, 0x31e731cc741d, 0x3518f38d584b,
   0x353549d07418, 0x2bd45a10b219, 0x318779d0340b, 0x33e762952410]

def area1 : Nat := 0x86d400000035df000010956ec2102520949f37fe970003d5b0000948252345af04e149e73c00027e09485358210f61fddf084000025234def84c000e7fc0b027e0000535bc87f21f9ff08400b02522315fa5fccff77c00002c00000002803a6a69fb08428b0000235d0003fbb2526315a7e09498d76803a6a694b08428b00000210a84e9eda7ee10527e00008536803feee9fb0ac28a0000000008428a0a6ec21002c09488d76a138537fdb

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2e64f9cc1204, 0x18f3947602, 0x1a8b95503a, 0x3518d2b4401d,
   0x1a8478e83b, 0x18c2b0ec03, 0x3508c9d87a09, 0x31c70ab47428,
   0x34e8c3d1503b, 0x33e853b16610]

def area2 : Nat := 0x3494410c0245010214d703584de59663009f0b618d35c30843796188f2935cd00039ed03100008620000379408535c39e43496188f2905011043df40000000966308dd426598a7a30c4171400000000000000d70f794de50000000349408586345011716188c237c2d8637fc30310d258623cadd73400086340c40310000f0b4c240003fc30310de58620c24349618dff3c00003121883093c2d86361880310de50000c24c0261888620501

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,1,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,1,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1624

namespace Seven.GateStar.Bank

theorem r012310441 : AllLabels ⟨0,1,2⟩ ⟨3,1,0⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs310F.fits Hubs441F.fits Hubs012N.sound Hubs310F.sound Hubs441F.sound false 2 Joint.F1624.selected Joint.F1624.complete

end Seven.GateStar.Bank
