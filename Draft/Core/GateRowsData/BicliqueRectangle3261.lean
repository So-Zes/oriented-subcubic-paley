module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs234NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3261

def table : Masks.Tables := Masks.Tables.stored Hubs234N.chart Hubs030F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a43590e15, 0x34887b4190b9, 0x199b654864, 0x1a4421905b,
   0x3017918c3a15, 0x180ac90a32, 0x184374c85c, 0x34887b4d8c07,
   0x3476b21cc60a]

def area0 : Nat := 0x2a6a65b6822fffce51fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,4⟩ ⟨0,3,0⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,4⟩ ⟨0,3,0⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3261

namespace Seven.GateStar.Bank

theorem r234030111 : AllLabels ⟨2,3,4⟩ ⟨0,3,0⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs234N.fits Hubs030F.fits Hubs111F.fits Hubs234N.sound Hubs030F.sound Hubs111F.sound false 0 Joint.F3261.selected Joint.F3261.complete

end Seven.GateStar.Bank
