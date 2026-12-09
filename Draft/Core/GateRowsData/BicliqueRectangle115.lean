module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs550FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F115

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs550F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3568cb88e23e, 0x32a8dab8ea06, 0x355718f80601, 0x2e257254e206,
   0x31b388f04411, 0x31c722a8ea05, 0x31b3a8f80c02, 0x638e04a1a40600,
   0x354571c07638, 0x3528daa8ea06, 0x3548caa47c06, 0x31b711c87c05]

def area0 : Nat := 0x7bf6c218a4bfffc637edbfcac5e4eaf790dfbfee23dfdfffd79e6c210a43b3fc437edbfca4560eae790dfbeee235dc7f7d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3398a3007829, 0x6370e63aa4f471, 0x3398e38d6e05, 0x34f8a280e21a,
   0x3488db486a1b, 0x2e3571d40a04, 0x3558cb80ec70, 0x3558c9c87806,
   0x3528db8d5471, 0x3548e3895c3e, 0x31c711c87805, 0x34b8e20c7806]

def area1 : Nat := 0x79048038822b484003fa6f9fe5ddaa0ba4e7583e2f79e0f4b7f0c8038822fcd4002b66ffde5dd9a2fbc7679be4bfff8fcf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x5c471228e05827]

def area2 : Nat := 0x52000008000000000008000000000000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F115

namespace Seven.GateStar.Bank

theorem r001041550 : AllLabels ⟨0,0,1⟩ ⟨0,4,1⟩ ⟨5,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs041F.fits Hubs550F.fits Hubs001N.sound Hubs041F.sound Hubs550F.sound true 1 Joint.F115.selected Joint.F115.complete

end Seven.GateStar.Bank
