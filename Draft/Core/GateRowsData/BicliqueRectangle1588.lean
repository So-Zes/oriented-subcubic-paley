module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs300FSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1588

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs300F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x65b236fac4f614, 0x5eeed48118260a, 0xcf608f42c1584209, 0xbe5d08b3f1203c14,
   0xca1d09029124280f, 0x65127743411814, 0x60cf35c1e0b40a, 0x67ef05a9f0ae14,
   0xcca4ab8579605812, 0xbd5d48f341689021, 0xbe5d09236120421e, 0x66321832d4b246]

def area0 : Nat := 0xd8b162cc13342c588562c5a8

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66520789f4b021, 0x67b0673ad4b021, 0x656903f968200a, 0x6568c3f9603c0d,
   0xbb59293481f0980a, 0xbb1b09448120160a, 0xcfe60f05b1f02809, 0xc25e6ba3c1201408]

def area1 : Nat := 0x8e000438c0e041030400003

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1588

namespace Seven.GateStar.Bank

theorem r012300415 : AllLabels ⟨0,1,2⟩ ⟨3,0,0⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs300F.fits Hubs415F.fits Hubs012N.sound Hubs300F.sound Hubs415F.sound false 2 Joint.F1588.selected Joint.F1588.complete

end Seven.GateStar.Bank
