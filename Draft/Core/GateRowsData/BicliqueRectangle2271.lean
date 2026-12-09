module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2271

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x681225e2388e1c, 0xcbe30f5701cc7822, 0x5d2ae46a0c9411, 0x680f6792f1240e,
   0x60eb0401d4a80c, 0x6ab41913a5064a, 0x648e6380e81003, 0x67ce954a349422,
   0x65eb03a9509411, 0x6811c58254a811, 0x6671d83ac8ee0c, 0x6aae3679d87001]

def area0 : Nat := 0x3451019c0007dfc161fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x60eee581d4820c, 0x6a519729cc7c01]

def area1 : Nat := 0x8004000926c0000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2271

namespace Seven.GateStar.Bank

theorem r024000415 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs415F.fits Hubs024N.sound Hubs000F.sound Hubs415F.sound false 1 Joint.F2271.selected Joint.F2271.complete

end Seven.GateStar.Bank
