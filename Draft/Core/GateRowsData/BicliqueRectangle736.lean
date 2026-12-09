module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs130FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F736

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs130F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc05e495419ecb432, 0x602c6439286a22, 0x688ed4d0d43411, 0xc0dbac6479681804,
   0xd21f4dd4e1505607, 0x666af3e17c6a11, 0x6667f3c97c6c11, 0x68ed6469206a07,
   0xd520f016322cfe29, 0x610f266a18ca22, 0x5b6ca59154860c, 0x62edb4b10c3a0c]

def area0 : Nat := 0x3fbc0007fb0b6d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6589f3f97c2209, 0x66efa66a184412, 0x685087918c4622, 0x611004aa148e22,
   0xd112c7c1c0d42207, 0xc498c7532168540c, 0xc2600c6428881c04, 0xd21b696218901801,
   0xcaa02ae419582201, 0xd55ecce521ec4402, 0xd2236ef4a9141804, 0xc0590a4439184407]

def area1 : Nat := 0x1100000000c160000864b492

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcaa02f1439ccce5a]

def area2 : Nat := 0x2004000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F736

namespace Seven.GateStar.Bank

theorem r002130154 : AllLabels ⟨0,0,2⟩ ⟨1,3,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs130F.fits Hubs154F.fits Hubs002N.sound Hubs130F.sound Hubs154F.sound false 2 Joint.F736.selected Joint.F736.complete

end Seven.GateStar.Bank
