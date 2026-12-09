module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2967

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs303F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc9e06f0643010856, 0x67303742fd024b, 0x6570377a5d021e, 0xcd644b650211060b,
   0x679215d2108423, 0xd11ecd063abd1a57, 0x679214b9f48413, 0x65af776a752044,
   0x69b1468abd1e48, 0xc2ddaaf521749012, 0xd09dae94c2348437, 0xcc5e6f05b210f042]

def area0 : Nat := 0x5bb1e2c58b362c58f1e6c78f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2967

namespace Seven.GateStar.Bank

theorem r123303544 : AllLabels ⟨1,2,3⟩ ⟨3,0,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs303F.fits Hubs544F.fits Hubs123N.sound Hubs303F.sound Hubs544F.sound false 1 Joint.F2967.selected Joint.F2967.complete

end Seven.GateStar.Bank
