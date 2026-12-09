module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs314FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2983

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs314F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab475c872, 0x18eb915639, 0x1ab2ace439, 0x1ab4755662,
   0x1ab3912639, 0x193474e439, 0x19f390e400, 0x1a0be9c8b9,
   0x19233d0040, 0x1ab390aa00, 0x1842acaa07, 0x1964055672]

def area0 : Nat := 0xffff7dbffffffffffffffdffe7bfff7ffffffdf7dbdefffffdfff7ff3ffffffbfbffffdffe7ff7ffffeff7ff7db1ffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab2c8e439]

def area1 : Nat := 0x4031850220d84402290094290000631c000427c00000018440000000000000000000000000000000000000000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2983

namespace Seven.GateStar.Bank

theorem r133314444 : AllLabels ⟨1,3,3⟩ ⟨3,1,4⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs314F.fits Hubs444F.fits Hubs133N.sound Hubs314F.sound Hubs444F.sound true 2 Joint.F2983.selected Joint.F2983.complete

end Seven.GateStar.Bank
