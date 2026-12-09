module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs355NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3380

def table : Masks.Tables := Masks.Tables.stored Hubs355N.chart Hubs303F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34d8a290980e, 0x34f85a851c07, 0x33980ba97e07, 0x628a450240800b,
   0x33979a18981c, 0x30b6b2c92207, 0x3338a36cd613, 0x34d841ac981c,
   0x333803a97e0e, 0x339592189c0d, 0x3006da18ae1c, 0x33985bc94048]

def area0 : Nat := 0x5bcfa75e5e3a35edfaffc7ffbffd5f9dfbdfebfff7bfffeffff5ef7ffeffffbfffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3005fac8fc13, 0x34485c207e0d, 0x34c842c8d65f]

def area1 : Nat := 0x7f0000000dda1500848c06ad5ec0756203dc0fe03d7f01bb42c01b5e807080580c88803f04ec00c6802820

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,5,5⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨3,5,5⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3380

namespace Seven.GateStar.Bank

theorem r355303114 : AllLabels ⟨3,5,5⟩ ⟨3,0,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs355N.fits Hubs303F.fits Hubs114F.fits Hubs355N.sound Hubs303F.sound Hubs114F.sound false 1 Joint.F3380.selected Joint.F3380.complete

end Seven.GateStar.Bank
