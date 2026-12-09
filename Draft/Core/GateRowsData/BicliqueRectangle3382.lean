module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs355NSound
public import Draft.Core.GateRowsData.Hubs411FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3382

def table : Masks.Tables := Masks.Tables.stored Hubs355N.chart Hubs303F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3424812c2407, 0x660b2471001e0b, 0x2c05a238800d, 0x666e8478481c0b,
   0x30f67a38aa13, 0x65f0f792001c07, 0x2ed509203809, 0x348742381e07,
   0x56490258781207, 0x60ecf60154380e, 0x682f3579001607, 0x666f040a00b013]

def area0 : Nat := 0x680403060c543e7aba000f810f9d187e43f88ffefffff5bfff77df7b778967fda35fffffadb7dfdfffffbb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34f792008e0d, 0x308742c8900b, 0x342922e49812, 0x3336eabd0e40,
   0x34868ae51c12, 0x33084bccac1c, 0x674f3238743809, 0x30f84b3c8e1f,
   0x3415ba443a07, 0x3094811c3c07, 0x33075920380f]

def area1 : Nat := 0xf54192fe78107a72ff7a8fef8d16a4c285e01f80684b4fc342802324009017fef5f1a25e6abea06ae9e5

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,5,5⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨3,5,5⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3382

namespace Seven.GateStar.Bank

theorem r355303411 : AllLabels ⟨3,5,5⟩ ⟨3,0,3⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs355N.fits Hubs303F.fits Hubs411F.fits Hubs355N.sound Hubs303F.sound Hubs411F.sound false 1 Joint.F3382.selected Joint.F3382.complete

end Seven.GateStar.Bank
