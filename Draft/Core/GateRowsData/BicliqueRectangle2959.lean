module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs300FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2959

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs300F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6510479abd2258, 0x6630458a30d457, 0xcc640e848968421e, 0xd1a42ea3e9802813,
   0xc8606f768a512058, 0x69cf975244fc48, 0x622f05ba65024b, 0x665215d1fcfa3f,
   0x6692374244981f, 0xd3a0cf04c8741e0b, 0x608f34d9f8f858, 0x62af158960980f]

def area0 : Nat := 0x59b1e2c58f1e6c78b363c58b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨3,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨3,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2959

namespace Seven.GateStar.Bank

theorem r123300121 : AllLabels ⟨1,2,3⟩ ⟨3,0,0⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs300F.fits Hubs121F.fits Hubs123N.sound Hubs300F.sound Hubs121F.sound false 1 Joint.F2959.selected Joint.F2959.complete

end Seven.GateStar.Bank
