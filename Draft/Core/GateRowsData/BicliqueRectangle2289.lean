module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs300FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2289

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs300F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3467ab10c210, 0x33e92aed187e, 0x2f5789102808, 0x17630c8218,
   0x30662a4d2420, 0x345761042408, 0x2cc491609620, 0x32677aecfe20,
   0x33e92ad90446, 0x5faf3411043c10, 0x650923c12c401e]

def area0 : Nat := 0x12f4860fffec23fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2289

namespace Seven.GateStar.Bank

theorem r024300111 : AllLabels ⟨0,2,4⟩ ⟨3,0,0⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs300F.fits Hubs111F.fits Hubs024N.sound Hubs300F.sound Hubs111F.sound false 1 Joint.F2289.selected Joint.F2289.complete

end Seven.GateStar.Bank
