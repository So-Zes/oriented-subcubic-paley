module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3353

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs303F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6772167910440c, 0xcf244d041958441b, 0x676ef419582209, 0x682af469dcac0b,
   0xcb646ed5a1282611, 0x65eb6469ac9611, 0x662f85e2390611, 0x662ee5e2589413,
   0x5de973c950220f, 0x6770774b591e22, 0x64ef0779ecac22, 0xd125f075b204960c]

def area0 : Nat := 0xd9b3e2b7fb152edcf06ac78b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65f087b2f0fc4c, 0x63eed58138940c, 0x645005e1283a09]

def area1 : Nat := 0x1538002000881000003

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3353

namespace Seven.GateStar.Bank

theorem r345303412 : AllLabels ⟨3,4,5⟩ ⟨3,0,3⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs303F.fits Hubs412F.fits Hubs345N.sound Hubs303F.sound Hubs412F.sound false 2 Joint.F3353.selected Joint.F3353.complete

end Seven.GateStar.Bank
