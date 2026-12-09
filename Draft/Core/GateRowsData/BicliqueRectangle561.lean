module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F561

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd56386a1d0c45210, 0xd4988b3539d43004, 0x60ae3571886a28, 0x5faec4e1c0a206,
   0x68cf43799c9208, 0x5fad763a48b210, 0x5d8a33d1406e20, 0x6ab03622ccba08,
   0x64d0071a40b230, 0x32e59a286210, 0x68cfd6e2486c10, 0x5faec51994c220]

def area0 : Nat := 0xfbe0000f9abe68

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68cca51a289208, 0x65d05701649030, 0x60ab3481e87028, 0x606c4411641001,
   0x5fcec4aa409208, 0x654e852a489210, 0x686f6762489020, 0x670ec4aa489208,
   0x68cd4499f4b230, 0x60a93429e8be28, 0xd494e9a218d43e1a, 0xc55eaec548782006]

def area1 : Nat := 0x10000001060c00026c4596

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xbf592c45517cb220, 0xbf5e8dc52a40b20a, 0xd4a04e363188bc20]

def area2 : Nat := 0x40100004010001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F561

namespace Seven.GateStar.Bank

theorem r002013244 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs244F.fits Hubs002N.sound Hubs013F.sound Hubs244F.sound false 2 Joint.F561.selected Joint.F561.complete

end Seven.GateStar.Bank
