module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs144NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3188

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs303F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67516792f17265, 0x34f8b290d65c, 0x6912781be10e5f, 0x6910b6b3011a6b,
   0x34f6ea910e5c, 0x6810b4ca1cb80e, 0x61ecf50a449c23, 0x69efc6b2005422,
   0x3488b375725c, 0x6750f782e52c4e, 0x30175a90d64e, 0x3086eae4c85c]

def area0 : Nat := 0x41bd76d0903ffffdedafe5fec530fffcc60e9abf7c00000b20213aff08a11bfebfd8f786feaffcffd9f7ebfdaff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33a923754887, 0x65916601bc6c0e, 0x33a923750e40, 0x34f642c89c07,
   0x34f8b358d632, 0x69f047e3214279, 0x69b016b300c856, 0x674dd439703e1d,
   0x69f3a87b010e4e, 0x6770f75a909c40, 0x69f1677320d25c, 0x616dd5021cb822]

def area1 : Nat := 0x18e8b6807b1ffe59ec1691225bfe3ff52581dec4203fedfff1044000061058f1006f683fd8cb5bdbd7bf31cedf7171c5c5

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x33a4e990b823, 0x6729d439702a0e, 0x64f0f772c8d632, 0x602c8601386423]

def area2 : Nat := 0xe1b68428928000809686d21a225a21eb025e19a84a0000000000000080640000000000800601900000008006001

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3188

namespace Seven.GateStar.Bank

theorem r144303454 : AllLabels ⟨1,4,4⟩ ⟨3,0,3⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs303F.fits Hubs454F.fits Hubs144N.sound Hubs303F.sound Hubs454F.sound false 1 Joint.F3188.selected Joint.F3188.complete

end Seven.GateStar.Bank
