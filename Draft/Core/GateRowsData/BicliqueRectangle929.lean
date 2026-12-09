module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs112FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F929

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs044F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x355711cc7404, 0x31b561cc7a06, 0x3528e3855a04, 0x6731a731800c04,
   0x6891e572b4e82c, 0x634e5561c8e23e, 0x6a2e6722b8ea04, 0x3558d3987a03,
   0x6a91d632acec06, 0x69ae5609d87c3a, 0x63ae1659bc8a00, 0x35472ab0ec38]

def area0 : Nat := 0xe3e7c70420dfb926456b17bc34a2580df21e605d40ca05953e3e7c70420dfb926456b1ef834a2580ff21e607d43cacd97

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3538e2a47401, 0x3528f2a4e802, 0x3548f2b4ea3c, 0x6a8e13b1800c04,
   0x5beaa3a0ec0602, 0x68d1d570e40a02, 0x638df399b4c002, 0x6a71a72b882c05,
   0x5ca813c1d0762c, 0x6370471ab07a06, 0x3538f389543e, 0x355712b87604]

def area1 : Nat := 0x1a2804ddf8c04067294a50203ecb56b86dbdc6d18d8a3849b0a2804ddf8c04067294a50203ecb56b06dbdc6d18d8a3809b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x632e5440e80a01, 0x6a51e609cc7c3a, 0x6a31a82278ec4d, 0x6711a56aa07200,
   0x688ad449907c01, 0x66ae53b9d87423]

def area2 : Nat := 0x1080000010002000000000100040118401000010c6b29c000008000080000200000000417c000908c000000105ee08c000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F929

namespace Seven.GateStar.Bank

theorem r004044112 : AllLabels ⟨0,0,4⟩ ⟨0,4,4⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs044F.fits Hubs112F.fits Hubs004N.sound Hubs044F.sound Hubs112F.sound true 2 Joint.F929.selected Joint.F929.complete

end Seven.GateStar.Bank
