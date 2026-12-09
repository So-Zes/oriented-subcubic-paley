module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2903

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs033F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨392,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a73f54661, 0x19b4558662, 0x30d7a24d147a, 0x34e9741dfa93,
   0x14da08621b, 0x19f350c651, 0x1a33558659, 0x1a3435468a,
   0x2a04f9e8c228, 0x1a33f5b8c3, 0x19b26cc430, 0x192b48d451]

def area0 : Nat := 0x7ffdffd6f17fffffbffff7ffd1c55bd7f7ffffcf7cfdfcfffffffdfffefffff3fffffffffe5ffdbfcf7cfffd804dffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x182a6cb618, 0x16e28d1461, 0x186bd14686, 0x19b2ccce30]

def area1 : Nat := 0xb175040735384f156dd01b3ec000d0368631144000337f8ce06f98de22298ff21e09c620a400000008790000000226d9ff

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨0,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨0,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2903

namespace Seven.GateStar.Bank

theorem r114033444 : AllLabels ⟨1,1,4⟩ ⟨0,3,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs033F.fits Hubs444F.fits Hubs114N.sound Hubs033F.sound Hubs444F.sound false 1 Joint.F2903.selected Joint.F2903.complete

end Seven.GateStar.Bank
