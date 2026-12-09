module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs025NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2326

def table : Masks.Tables := Masks.Tables.stored Hubs025N.chart Hubs030F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a4419902a, 0x167a90b823, 0x1a421c8015, 0x180b75002a,
   0x3489d490d64d, 0x1a1b20f22a, 0x16a990aa15, 0x3486ea1cb81d,
   0x3016b2d09c2a, 0x3306b27cc84e, 0x348359004607, 0x2dd471388e14]

def area0 : Nat := 0xdf1918001bbe8001f73a0ffbffff01a0000dffffbf35fcf800001400d003fffdef7ffff9ffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1641e4a62a, 0x2c8592749c0e, 0x1a0c591c32, 0x175ac8c85c,
   0x3396429cd64e]

def area1 : Nat := 0x80022c60107c0041a3e20d2000000000000f644061fe035e0a844f00bbac07da3fc07fd6000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,5⟩ ⟨0,3,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,5⟩ ⟨0,3,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2326

namespace Seven.GateStar.Bank

theorem r025030111 : AllLabels ⟨0,2,5⟩ ⟨0,3,0⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs025N.fits Hubs030F.fits Hubs111F.fits Hubs025N.sound Hubs030F.sound Hubs111F.sound false 1 Joint.F2326.selected Joint.F2326.complete

end Seven.GateStar.Bank
