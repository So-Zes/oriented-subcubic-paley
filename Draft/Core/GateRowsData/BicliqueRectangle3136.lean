module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs135NSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3136

def table : Masks.Tables := Masks.Tables.stored Hubs135N.chart Hubs030F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a7b3d0040, 0x1964056487, 0x30169258b847, 0x31187a58da55,
   0x1792e4d632, 0x34899b00ce55, 0x17d3ac801c, 0x19d2c90e07,
   0x34f9a3e9e44f, 0x34aa433d4c8e, 0x32c69b013479, 0x196404f24e]

def area0 : Nat := 0x6c9d62f5ab13a45ff1efffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34d4ea008032, 0x34f9636cb80e, 0x2cf5ca38aa47, 0x2c8592988007]

def area1 : Nat := 0x21a3e60400046d80000000036

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨1,3,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3136

namespace Seven.GateStar.Bank

theorem r135030444 : AllLabels ⟨1,3,5⟩ ⟨0,3,0⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs135N.fits Hubs030F.fits Hubs444F.fits Hubs135N.sound Hubs030F.sound Hubs444F.sound false 2 Joint.F3136.selected Joint.F3136.complete

end Seven.GateStar.Bank
