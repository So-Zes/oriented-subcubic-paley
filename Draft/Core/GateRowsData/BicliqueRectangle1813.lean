module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs311FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1813

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs311F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x32e91c15e8bb, 0x19b3b18608, 0x19f495c0bb, 0x186a6d2420,
   0x31049a04fc10, 0x325599e8b057, 0x18e389223b, 0x32668b2d8420,
   0x30579b88f459, 0x352469f09220, 0x32e7a1f4e259, 0x31b4da488613]

def area0 : Nat := 0xffefdaffbefffd9aeffffc2ba092ffdc699ff7d9aefbcffedffef39ffb5ffffeefafdafe7c000000338def271977f5ffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2f438964420a, 0x318619246010, 0x34e542485020, 0x3538c9d8780a,
   0x35272ab8e04c, 0x1aac6d3274, 0x19f495763c, 0x34c70310a206,
   0x325702e0b018, 0x3558e381223b, 0x1aa469c00d, 0x18f2a8fc03]

def area1 : Nat := 0x886bb57ea5a6b29edd124fffc61004036930a85966fe7ef3aa02d0c3bab8000ced77b7e7a800004000001edf9c7a6aac03

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1813

namespace Seven.GateStar.Bank

theorem r013311111 : AllLabels ⟨0,1,3⟩ ⟨3,1,1⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs311F.fits Hubs111F.fits Hubs013N.sound Hubs311F.sound Hubs111F.sound true 1 Joint.F1813.selected Joint.F1813.complete

end Seven.GateStar.Bank
