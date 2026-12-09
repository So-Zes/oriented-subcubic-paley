module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2277

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x684f45cab4b217, 0x5f8e36b994802e, 0x5eaf273248a024, 0x68d086a2086230,
   0x698fc6a2350030, 0x6850d75ab8802e, 0xd4e851b713088e2e, 0x698fc77238a206,
   0x6a8f543a00a024, 0x620f2509dca224, 0x5fad4329548a2e, 0x69d0d67b0cd417]

def area0 : Nat := 0x180000fffd009fdfffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd1994712a9402e02]

def area1 : Nat := 0x10c4000000000000000240000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2277

namespace Seven.GateStar.Bank

theorem r024000514 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs514F.fits Hubs024N.sound Hubs000F.sound Hubs514F.sound false 1 Joint.F2277.selected Joint.F2277.complete

end Seven.GateStar.Bank
