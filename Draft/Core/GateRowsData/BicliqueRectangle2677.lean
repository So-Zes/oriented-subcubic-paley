module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs533FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2677

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs533F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3298ab511461, 0x3366e304d461, 0x33686a6cc228, 0x33c8ab511430,
   0x3216e26ca228, 0x2fd6a2fca21b, 0x33a8ab51868a, 0x34e813713651,
   0x2fb6e26d1451, 0x3364e9a8c218, 0x2fb4da00aa2f, 0x3297eb51221b]

def area0 : Nat := 0x4f36bddc7bfa6f9b5eee7dfff5cdaf76ac5ffbe6d7bbdf7ffd536b4588bffef9b5e2e78aff5cd8216aeeff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6049b288c85010, 0x33686a98d461, 0x2f251954401a, 0x33680b70d461,
   0x2dc4d9aca228, 0x33a8ab511430, 0x3166e26ca228, 0x34e86bc93610,
   0x31586b3d860f]

def area1 : Nat := 0x3e643677bf3f9f32011b9df00a00008c02c807cc8346c76403e641a56301b9f321b3b1d9fce000d0169ff8

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨5,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨5,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2677

namespace Seven.GateStar.Bank

theorem r035533114 : AllLabels ⟨0,3,5⟩ ⟨5,3,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs533F.fits Hubs114F.fits Hubs035N.sound Hubs533F.sound Hubs114F.sound true 0 Joint.F2677.selected Joint.F2677.complete

end Seven.GateStar.Bank
