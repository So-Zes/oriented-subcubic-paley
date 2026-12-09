module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2474

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34680b506008, 0x3488ab30c818, 0x33686b1d8632, 0x34e8ab0cc837,
   0x2dc6b2286430, 0x34e86b213667, 0x2dd4ea290e61, 0x2fe6d359145b,
   0x2a4321449c28, 0x697156e29c5017, 0x346859a8c215, 0x3156e249145c]

def area0 : Nat := 0xbff2fbc9d77def64bfffffffef7fefbfb3fffffffffffffffb4f253cdf7ffff64bfffffffef7fefff92ffffffffffff7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2c8451acc218, 0x347641acd418]

def area1 : Nat := 0x101a520001a5200000100000a520848a500100a5208008400101a520001a5200000100000a520848a500100a520800840

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2474

namespace Seven.GateStar.Bank

theorem r034443141 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs141F.fits Hubs034N.sound Hubs443F.sound Hubs141F.sound true 0 Joint.F2474.selected Joint.F2474.complete

end Seven.GateStar.Bank
