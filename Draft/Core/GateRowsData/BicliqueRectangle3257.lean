module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs234NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3257

def table : Masks.Tables := Masks.Tables.stored Hubs234N.chart Hubs003F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x63cf3719f04201, 0x3518d2b0e03b, 0x6a72b8f395c4aa, 0x650e5669cc9038,
   0x3518d3815876, 0x6a32873b895875, 0x353709d87404, 0x31870aa8e605,
   0x67f238d3989e01, 0x3508db98e83d, 0x3548f381503b, 0x3508cab4ec38]

def area0 : Nat := 0x8401490400bffd400bff7fff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6370373b988c02, 0x6a71e8d3941404, 0x63cf169aa81a04]

def area1 : Nat := 0x148000000044251e54308000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,4⟩ ⟨0,0,3⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,4⟩ ⟨0,0,3⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3257

namespace Seven.GateStar.Bank

theorem r234003112 : AllLabels ⟨2,3,4⟩ ⟨0,0,3⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs234N.fits Hubs003F.fits Hubs112F.fits Hubs234N.sound Hubs003F.sound Hubs112F.sound false 0 Joint.F3257.selected Joint.F3257.complete

end Seven.GateStar.Bank
