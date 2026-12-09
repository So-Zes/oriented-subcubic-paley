module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2257

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcb23683381842203, 0x68d405e234ee11, 0x65f1b83b391a22, 0x6812274a908e1c,
   0x60ee9581dc6022, 0x68095469449411, 0x636ee51a34640c, 0x5aca94720cc254,
   0xbb9c49b419d48005, 0x644bc51950940c, 0x6812274ac0a831, 0x691077726c8a03]

def area0 : Nat := 0xc31694ffffe045fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2257

namespace Seven.GateStar.Bank

theorem r024000154 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs154F.fits Hubs024N.sound Hubs000F.sound Hubs154F.sound false 1 Joint.F2257.selected Joint.F2257.complete

end Seven.GateStar.Bank
