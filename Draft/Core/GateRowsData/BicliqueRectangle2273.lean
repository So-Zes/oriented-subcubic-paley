module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2273

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6591d6b0d85420, 0x69119662388a15, 0x68322641384602, 0x5c8a44e9908007,
   0x602eb5520c822a, 0x6913a64200720e, 0x6a8ce522088e23, 0x680d65c9905401,
   0x683083c9709c1c, 0x6811c6421cb822, 0x658ee521ac9c3d, 0x62d01679c8641c]

def area0 : Nat := 0x345ff1fe04dfdfd0d0fffff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x60edd5821cb80c, 0xd55907235994aa22]

def area1 : Nat := 0x2600000000080

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2273

namespace Seven.GateStar.Bank

theorem r024000424 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs424F.fits Hubs024N.sound Hubs000F.sound Hubs424F.sound false 1 Joint.F2273.selected Joint.F2273.complete

end Seven.GateStar.Bank
