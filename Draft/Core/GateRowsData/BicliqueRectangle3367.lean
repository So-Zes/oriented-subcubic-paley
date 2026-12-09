module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs154FSound
public import Draft.Core.GateRowsData.Hubs330FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3367

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs330F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a91c712548a1a, 0x687404a9c4a811, 0x6711b71aa51a0c, 0xc6ddc84418f8220c,
   0x638ce469c09422, 0xd523ee3549141e0c, 0xd4a32b6418f83c11, 0xc89d2af22878220c,
   0x6a8f67029cee3c, 0x65ef67738c8a11, 0x65f1b83b391a22, 0x632ee4e1c09422]

def area0 : Nat := 0x25affee1faf3f2e6ff76ed797

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a9434e1dc6a11, 0x6a8e946914320c, 0x6610e7fb191a22]

def area1 : Nat := 0x4c00004209000200009

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3367

namespace Seven.GateStar.Bank

theorem r345330154 : AllLabels ⟨3,4,5⟩ ⟨3,3,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs330F.fits Hubs154F.fits Hubs345N.sound Hubs330F.sound Hubs154F.sound false 2 Joint.F3367.selected Joint.F3367.complete

end Seven.GateStar.Bank
