module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs352FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3110

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs433F.chart Hubs352F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2fd6a2b11461, 0x69d156230d56a9, 0x34e9b434de51, 0x34ea344188a3,
   0x68cd4451a86006, 0x34ea34d9949b, 0x5b8a345184b420, 0x31561a8d3665,
   0x34e8036d8861, 0x3368ac35fa36, 0x34ea34da2031, 0x31c7f371ae61]

def area0 : Nat := 0x3fff0003ffff7ff0630002afaffff5ffcffffff308e10d0003fff0e7cffefffdfffbbfffffbfffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2df622fd1451, 0x35186a8ca228, 0x2fd6e228c204]

def area1 : Nat := 0x29b8000000000091cc000b9fca6e91ce473d1ec000b9ffe7f00000000000000000300900030090000000c0240000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨4,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨4,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3110

namespace Seven.GateStar.Bank

theorem r134433352 : AllLabels ⟨1,3,4⟩ ⟨4,3,3⟩ ⟨3,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs433F.fits Hubs352F.fits Hubs134N.sound Hubs433F.sound Hubs352F.sound false 2 Joint.F3110.selected Joint.F3110.complete

end Seven.GateStar.Bank
