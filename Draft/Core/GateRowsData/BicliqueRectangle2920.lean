module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2920

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs000F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69d2f773396045, 0x654f6772f10671, 0x60ece61af10654, 0x681227b3a5c045,
   0x68d405e234ee11, 0x69d2f8b41d8677, 0x69d33843a56062, 0x648fa712f0c44a,
   0x6812274b80ee45, 0x6a94083a54a811, 0x65edc58228a245]

def area0 : Nat := 0x7cb162c58b962e58b963c58b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2920

namespace Seven.GateStar.Bank

theorem r123000154 : AllLabels ⟨1,2,3⟩ ⟨0,0,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs000F.fits Hubs154F.fits Hubs123N.sound Hubs000F.sound Hubs154F.sound false 1 Joint.F2920.selected Joint.F2920.complete

end Seven.GateStar.Bank
