module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs350FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F875

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs350F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3508d3d1ca74, 0x3538f2b46604, 0x317569cccc02, 0x31a70ab0ec3d,
   0x350730f41204, 0x3538d3952474, 0x3183b1047a01, 0x6a6a7290b84002,
   0x350973987404, 0x3538f2b52e02, 0x3518d2b0ec54, 0x3378f0f46601]

def area0 : Nat := 0x7f013f400004404dfa000007dffffffffff8000000000003dfffffffffffff7fffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3187f3607a04, 0x351561d8923a]

def area1 : Nat := 0xbe00556000000000000000002f8015580000001f23000007f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨3,5,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨3,5,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F875

namespace Seven.GateStar.Bank

theorem r002350141 : AllLabels ⟨0,0,2⟩ ⟨3,5,0⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs350F.fits Hubs141F.fits Hubs002N.sound Hubs350F.sound Hubs141F.sound false 2 Joint.F875.selected Joint.F875.complete

end Seven.GateStar.Bank
