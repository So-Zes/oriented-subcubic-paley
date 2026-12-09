module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2948

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs030F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68914632990c35, 0x68f41833657e86, 0x68ef978ae06e12, 0xd2e40ff78b594e2f,
   0x6731469270dc27, 0x6730263288c65f, 0x69aff6fafcdc26, 0x6711163a9cbe2f,
   0x68edb67a690c5f, 0x668ff6da18be40, 0x622db53a19005f, 0xd3672c963af96a5b]

def area0 : Nat := 0x59b172c5cf96ffdef9feedfb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨0,3,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨0,3,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2948

namespace Seven.GateStar.Bank

theorem r123030211 : AllLabels ⟨1,2,3⟩ ⟨0,3,0⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs030F.fits Hubs211F.fits Hubs123N.sound Hubs030F.sound Hubs211F.sound false 1 Joint.F2948.selected Joint.F2948.complete

end Seven.GateStar.Bank
