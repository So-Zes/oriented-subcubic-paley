module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs025NSound
public import Draft.Core.GateRowsData.Hubs411FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2323

def table : Masks.Tables := Masks.Tables.stored Hubs025N.chart Hubs000F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19f2ccb210, 0x2e15da491c15, 0x31e39904761c, 0x32e59a00ea10,
   0x3253a1248e23, 0x2f2761e8a22a, 0x35372b307a0e, 0x33e701543810,
   0x1762489210, 0x18abd08200, 0x2d4491e4b215, 0x18eb112408]

def area0 : Nat := 0x6bf5ede80a3fffa1fef7f80fe03f9f77fd797fffffbffffffe800fdc9ec0037fffffffffffffbfffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x305599007c08, 0x3538d3d5c210, 0x2f4351549223]

def area1 : Nat := 0xce03c8001fc06701e4000fe0344600a0000b1dc6f90003f80ebcc0200002de110000000003f9f108006a

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,5⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,5⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2323

namespace Seven.GateStar.Bank

theorem r025000411 : AllLabels ⟨0,2,5⟩ ⟨0,0,0⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs025N.fits Hubs000F.fits Hubs411F.fits Hubs025N.sound Hubs000F.sound Hubs411F.sound false 1 Joint.F2323.selected Joint.F2323.complete

end Seven.GateStar.Bank
