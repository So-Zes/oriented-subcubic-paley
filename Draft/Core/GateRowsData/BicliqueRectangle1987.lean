module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs304FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1987

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs304F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨28,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a7c3d8010, 0x2f475a90b208, 0x2cc491e49220, 0x325599e8b057,
   0x32e82accb216, 0x316499dc9410, 0x2b357a28ba15, 0x346759908808,
   0x34880b5c8e10, 0x3017a238f420, 0x33a783a4b008, 0x3489a9e45424]

def area0 : Nat := 0x14700ae16f45bf021c1bb122c5bf16fc4a716fc48b16785be1618c0312545860e7c79f0efcf9f0e7c39f3e7cdbf0efc586

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1591e4b823, 0x301791544607, 0x31068a4d0210, 0x32668b214c20,
   0x1a7b3d481c, 0x17630c9210, 0x19f495d810, 0x30875b590e47,
   0x2f04ea34f020, 0x2d3601642a0e, 0x193459ac87, 0x199bc90e15]

def area1 : Nat := 0x3491da04a04015c6457804a173907e910804a01fa14a55dbe03fd5e04a3577909c00013d000000024270001554f7ffd5f

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a443c8007, 0x1809e89c23, 0x19d2cd0e5c, 0x1933454620,
   0x17ea4d0210, 0x196bd11420, 0x32e762cd2415, 0x2f56ea002008]

def area2 : Nat := 0x8007425390c000800c0000001001390e001800d001c0064240000086800c61c0000000021a08710404100000086021820c

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1987

namespace Seven.GateStar.Bank

theorem r014304111 : AllLabels ⟨0,1,4⟩ ⟨3,0,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs304F.fits Hubs111F.fits Hubs014N.sound Hubs304F.sound Hubs111F.sound true 2 Joint.F1987.selected Joint.F1987.complete

end Seven.GateStar.Bank
