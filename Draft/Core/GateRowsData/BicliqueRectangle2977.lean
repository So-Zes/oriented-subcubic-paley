module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2977

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs333F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcd1fae26a2e52451, 0xd521ad361ad49e28, 0xd3a2ad466a68e234, 0x6ad19622c94651,
   0x6a8f56a2b91040, 0x69cc4619a8c220, 0x69d054b1b4c21c, 0x638e0532488e18,
   0x669246fae4d451, 0x69cfd60a00920e, 0x695155d988c218, 0x636f44d9d49e07]

def area0 : Nat := 0x408162c58f9e2c58b966ed8b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69d0c4d220c030, 0x6690d6fb051028, 0x668d4609886816, 0x68ca947228c200]

def area1 : Nat := 0x183000010004000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2977

namespace Seven.GateStar.Bank

theorem r123333514 : AllLabels ⟨1,2,3⟩ ⟨3,3,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs333F.fits Hubs514F.fits Hubs123N.sound Hubs333F.sound Hubs514F.sound false 1 Joint.F2977.selected Joint.F2977.complete

end Seven.GateStar.Bank
