module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs115FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2761

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs000F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a146732a13674, 0x6a71e729bc0a02, 0xd31ccc23a0f42e11, 0x31971aa0e23a,
   0x630e13c9ccba24, 0x6ad548c1c47006, 0x630ad3b0c45401, 0xd321ee13b0e8380e,
   0xbf5c2c03a0f42e11, 0x66d1a56a1cec03, 0x6811e70a74c204, 0xd3220e1398f45c22]

def area0 : Nat := 0x2dee7eeafabfe2cd9f36ec79f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd1a1ee63a0e8480c, 0xd3dc2a3398e85c22]

def area1 : Nat := 0x6500e4000fe000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2761

namespace Seven.GateStar.Bank

theorem r045000115 : AllLabels ⟨0,4,5⟩ ⟨0,0,0⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs000F.fits Hubs115F.fits Hubs045N.sound Hubs000F.sound Hubs115F.sound false 2 Joint.F2761.selected Joint.F2761.complete

end Seven.GateStar.Bank
