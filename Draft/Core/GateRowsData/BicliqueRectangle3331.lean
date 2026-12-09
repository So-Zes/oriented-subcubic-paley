module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3331

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs033F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66322419305e1f, 0x5ecf051264fc45, 0x65f0458a80b022, 0x681317b1f8a810,
   0x67aea69244a811, 0x65eb7469244413, 0x65f23582347e22, 0x6632559ac0a811,
   0x654ee5e244a81f, 0x65f0774adcfc0c, 0x5eace5e244200d, 0x646cc3b9649822]

def area0 : Nat := 0x2daffefe79b2f2d79bdffc78f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65f2374aecf022]

def area1 : Nat := 0x10000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3331

namespace Seven.GateStar.Bank

theorem r345033415 : AllLabels ⟨3,4,5⟩ ⟨0,3,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs033F.fits Hubs415F.fits Hubs345N.sound Hubs033F.sound Hubs415F.sound false 2 Joint.F3331.selected Joint.F3331.complete

end Seven.GateStar.Bank
