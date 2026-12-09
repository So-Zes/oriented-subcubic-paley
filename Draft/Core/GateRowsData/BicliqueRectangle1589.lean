module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs300FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1589

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs300F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcadeee836930421e, 0xcd204de309603c1d, 0xcf6431f6f295100d, 0xc45d4c44f9f4f62c,
   0xba99699481a0961e, 0xcc660f35d2c4fa13, 0x64f1178264960b, 0xcee08f35aabc9827,
   0xc1162913d984ae0d, 0xcc608f36e158981f, 0x30273b4d167c30160401e, 0xcb612de45978b01f]

def area0 : Nat := 0x58b142c50a162c58b1e3c70f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcc5deea58a28fa13, 0xbe1d0c348920880b, 0xd39d49948204900f, 0xcae1ae868a40981e]

def area1 : Nat := 0x81020408100000000200080

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1589

namespace Seven.GateStar.Bank

theorem r012300424 : AllLabels ⟨0,1,2⟩ ⟨3,0,0⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs300F.fits Hubs424F.fits Hubs012N.sound Hubs300F.sound Hubs424F.sound false 2 Joint.F1589.selected Joint.F1589.complete

end Seven.GateStar.Bank
