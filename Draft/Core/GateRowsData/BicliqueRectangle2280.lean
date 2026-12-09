module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs112FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2280

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs030F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcee3f0677a310825, 0x63ec54fa188412, 0x63ede4b22ca412, 0x5fcdf5b23c841d,
   0xc7dfcc74e210d212, 0x66edb5b210661d, 0x63ede62a109612, 0xcc23ede5322c2407,
   0xd223f0968318c643, 0xcd192a2421788009, 0x6933f84a3cd64b, 0x676ed52a10c009]

def area0 : Nat := 0x184d000212bfdfc0007dfdf7f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6871f682209612, 0xd1d6c6625908461d, 0xd2e0cef68198841d, 0xc39deeb421081409,
   0xb798a842f0cc3a12]

def area1 : Nat := 0x8260000836a09b

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,3,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,3,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2280

namespace Seven.GateStar.Bank

theorem r024030112 : AllLabels ⟨0,2,4⟩ ⟨0,3,0⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs030F.fits Hubs112F.fits Hubs024N.sound Hubs030F.sound Hubs112F.sound false 1 Joint.F2280.selected Joint.F2280.complete

end Seven.GateStar.Bank
