module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3335

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs033F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66f1774a785617, 0x66aca4fa0ca817, 0xd31e8a1248d8320d, 0x66eb04fa2ca417,
   0x6853774a78a417, 0x644d7459404819, 0xd0d8e9e491142e08, 0xd31eaf0509e06c17,
   0x66f2f8bb78d82e, 0x686d84f1a4bc17, 0xcde20b3490d82e11, 0x66b174f9285c25]

def area0 : Nat := 0x51b3e041df962c58b02ac581

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66f134fa344819, 0x66b174f9b0bc19, 0x5fcca5ea788a24, 0x6933552a0c6c17,
   0x66afe6922ca42e, 0x698f4529e06c17, 0x66afe5ba94a419, 0x698f44f2086c17]

def area1 : Nat := 0x800139480430cc80b60004a

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3335

namespace Seven.GateStar.Bank

theorem r345033451 : AllLabels ⟨3,4,5⟩ ⟨0,3,3⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs033F.fits Hubs451F.fits Hubs345N.sound Hubs033F.sound Hubs451F.sound false 2 Joint.F3335.selected Joint.F3335.complete

end Seven.GateStar.Bank
