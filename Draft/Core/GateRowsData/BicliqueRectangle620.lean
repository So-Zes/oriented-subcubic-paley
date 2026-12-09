module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F620

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x622db512246e21, 0x624a3478f06c1b, 0x670fd713289626, 0x685377f29c6c27,
   0x68b00683295a85, 0xb7994a1420f05a04, 0xcda00e6270d85600, 0xc4d4e9e1e8b44609,
   0xd1204ca4d9985419, 0xd5202a32a0dc5424, 0x63d16691c49e2e, 0x68ced4e1c4ca2f]

def area0 : Nat := 0xf5dd004d27b468

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x691387e3249417, 0x6a50071b28ea00, 0x6890263a845c23, 0x66b1372a785429,
   0x68918531bc5818, 0x626e34fa14d02e, 0x68b1e6a348ce2e, 0x6a347889b46e17,
   0x6a71d6ca1cde02, 0x66ee2572187236, 0x6ab176d9c8ca3c, 0x636e46527ce25f]

def area1 : Nat := 0xa200002d84016

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd468a84368d82e01, 0xc6a04d3681945c02, 0xb2958a6279084804, 0xd2234d3559d06c04,
   0xb954a713697c7629]

def area2 : Nat := 0xb81

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F620

namespace Seven.GateStar.Bank

theorem r002040145 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs040F.fits Hubs145F.fits Hubs002N.sound Hubs040F.sound Hubs145F.sound false 2 Joint.F620.selected Joint.F620.complete

end Seven.GateStar.Bank
