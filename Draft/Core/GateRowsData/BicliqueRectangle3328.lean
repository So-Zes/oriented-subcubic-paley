module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3328

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs033F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x688bc469282e08, 0x64cee4aa0c9210, 0xcbe0eee41974a841, 0x680f44a9648a08,
   0xce1d89b491244420, 0x654f653a48920c, 0x644d9582188a0c, 0x65f257e3489422,
   0x654fd5e248b210, 0x688f45e1889408, 0x644e9511284820, 0x66d1553a28c208]

def area0 : Nat := 0x1daf45be5ae7eacd8f763cd8f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65f226caf16622, 0x6812282ac10a11, 0xce5d2b1491242208]

def area1 : Nat := 0x16000012e000000000001

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3328

namespace Seven.GateStar.Bank

theorem r345033241 : AllLabels ⟨3,4,5⟩ ⟨0,3,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs033F.fits Hubs241F.fits Hubs345N.sound Hubs033F.sound Hubs241F.sound false 2 Joint.F3328.selected Joint.F3328.complete

end Seven.GateStar.Bank
