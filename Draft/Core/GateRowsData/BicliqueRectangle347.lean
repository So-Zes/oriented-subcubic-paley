module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs223FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F347

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x356731d87a01, 0x3518f3955aab, 0x355a8464e63d, 0x356a83955004,
   0x31a548ec0803, 0x2e554aa0e83b, 0x3538eb98ec04, 0x63b1a6aa60ec5c,
   0x2e2549cc7604, 0x32e8d394e63d, 0x352561d80c01, 0x3528c1d00a02]

def area0 : Nat := 0xa77885164b230c10e7edf9ff8000cf3c40173fc25054f285cc6fd29e5a5adf7f4df4dfedfc802c11715fd6dea7f5ee4db6

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5c29a3b16c0200, 0x3518e3940a02, 0x3508eaa0e601, 0x3558f0f87602,
   0x31c70aa00803, 0x3508c385123a, 0x3458d3395a04, 0x354732b9503d,
   0x354a8c65cc3b, 0x3518d308e601, 0x3508e405ca02, 0x318541d47403]

def area1 : Nat := 0x293144909a7ffb2888578fb6c0001aee962088265ba9ac60daa78c4fb11e6480100d23194400000004402948c2fb95c29e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31b8c3995473, 0x2e2398e87001, 0x352a8384ec3b, 0x319731cce03b,
   0x33c8d2b0ea3b, 0x35190b8d5876, 0x351883947c04, 0x3528c394ec17,
   0x3538d2b0ea64, 0x3548c398e604, 0x626ad518ec5c0c]

def area2 : Nat := 0x46f91f4043052247b755d42681f5c134000c77800006f11f6402709f00078c7442a29c0208000000018a00212db00039ff

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F347

namespace Seven.GateStar.Bank

theorem r001140223 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨2,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs223F.fits Hubs001N.sound Hubs140F.sound Hubs223F.sound true 0 Joint.F347.selected Joint.F347.complete

end Seven.GateStar.Bank
