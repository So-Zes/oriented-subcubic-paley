module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs232FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3071

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs343F.chart Hubs232F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33367ac91c40, 0x341843ad7272, 0x32c7d390aa1c, 0x341923916447,
   0x34f923ad0055, 0x34679268f255, 0x17d2c91c47, 0x30f67ae4f247,
   0x30875b74f255, 0x341923352680, 0x32c7d33cd640, 0x3347ebc8f255]

def area0 : Nat := 0x231c0000002fff4fff9fff7fc000bffc000effe9fa5ffefffa9b4000403976f4fff9fffffd00effff85eefff85efffcadf

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x341923913480, 0x2fa56a90f25a, 0x199bad2c80, 0x2fa679ac8007,
   0x3269233d7243, 0x3487d3c8f21c, 0x19233d640e, 0x33367b210055,
   0x3419a3e99e80, 0x341791acaa44, 0x353a43c92c7c, 0x32c8f405e255]

def area1 : Nat := 0x125b53fe67f99cc000000000053fe67fe17925b11500000003aff11536ff99fc0001bff04f115267f0003f69

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3071

namespace Seven.GateStar.Bank

theorem r134343232 : AllLabels ⟨1,3,4⟩ ⟨3,4,3⟩ ⟨2,3,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs343F.fits Hubs232F.fits Hubs134N.sound Hubs343F.sound Hubs232F.sound false 2 Joint.F3071.selected Joint.F3071.complete

end Seven.GateStar.Bank
