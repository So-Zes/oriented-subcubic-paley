module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs300FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2091

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs300F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17630c9210, 0x325599e8b057, 0x2ec4da290431, 0x3157a1246010,
   0x32e7a2ecfa78, 0x1933454620, 0x32e82accb216, 0x336761e83008,
   0x2cc499e82409, 0x3367c3d0c020, 0x34692aecf02c, 0x2f5751b4c208]

def area0 : Nat := 0x35ab522d5cbd2f2d7e9d3eeff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2973d1682410, 0x33e90429a8bb, 0x2ec4ca60c208, 0x65d03761242c12,
   0x60aaf49124581d, 0x65aec59a484e09]

def area1 : Nat := 0x6401180d44c0950214180

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨3,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨3,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2091

namespace Seven.GateStar.Bank

theorem r015300111 : AllLabels ⟨0,1,5⟩ ⟨3,0,0⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs300F.fits Hubs111F.fits Hubs015N.sound Hubs300F.sound Hubs111F.sound false 2 Joint.F2091.selected Joint.F2091.complete

end Seven.GateStar.Bank
