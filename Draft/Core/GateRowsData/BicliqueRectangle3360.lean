module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs541FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3360

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs303F.chart Hubs541F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67723749144409, 0x657223b950841d, 0x6551077af09411, 0x606e95823c9615,
   0x612ee581dc840c, 0x64ef05e20c9645, 0x654ef5b2c0ac11, 0xd02612374900441d,
   0x64ef7672f10611, 0x63eb741928240c, 0x680ee68264a812, 0x654b0469ecac0d]

def area0 : Nat := 0xf83541ef02122cdab327c98b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65edd479dca822, 0x6772f7b1ecac22, 0x6832f772d0f645, 0x6811f581bc8a0c,
   0x65f226bad90611, 0x67707672f0a022, 0xc1ddea0439281e0c]

def area1 : Nat := 0x1ec26a4bf2c020008c00400

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3360

namespace Seven.GateStar.Bank

theorem r345303541 : AllLabels ⟨3,4,5⟩ ⟨3,0,3⟩ ⟨5,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs303F.fits Hubs541F.fits Hubs345N.sound Hubs303F.sound Hubs541F.sound false 2 Joint.F3360.selected Joint.F3360.complete

end Seven.GateStar.Bank
