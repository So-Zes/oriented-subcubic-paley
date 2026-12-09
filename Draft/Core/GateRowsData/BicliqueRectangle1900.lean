module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1900

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs434F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a5508c8e04218, 0x3528cb807c18, 0x3558ab8d503e, 0x35471aa4e028,
   0x3558e3815214, 0x3368cb8cea3e, 0x3528d8e0420d, 0x3548cb80ea1b,
   0x3198a2a4ce10, 0x63918551c0600a, 0x3558cc14f438, 0x6a5298d9fcc438]

def area0 : Nat := 0x4046218e43fdcfb10beffedbeefaee3be43fbfbe3feffffff4046218e41fdefb10967dadaeefaeebee62dbffe3fefdffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3558cb80a202, 0x2db59a18e038, 0x35292b8cf80f, 0x31c571c0260a,
   0x325719c4b23c, 0x2fb71b64e23c, 0x6ab2d833f5c0a9, 0x3547eb815c75,
   0x355702a49843, 0x33e7a388ea3c, 0x31c712a4ce3e, 0x68b2e519d4a63c]

def area1 : Nat := 0xdc00000000270998c3101ac642212842b01d463a218443600f481b00240adaa086ff3fb5e7be9b6e3f137cebc2da7cbd2

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1900

namespace Seven.GateStar.Bank

theorem r013434414 : AllLabels ⟨0,1,3⟩ ⟨4,3,4⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs434F.fits Hubs414F.fits Hubs013N.sound Hubs434F.sound Hubs414F.sound true 0 Joint.F1900.selected Joint.F1900.complete

end Seven.GateStar.Bank
