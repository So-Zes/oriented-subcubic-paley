module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F402

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31972274e439, 0x356642287601, 0x3368ab711430, 0x3467eb51868a,
   0x34f8eaace405, 0x3488eb907800, 0x33a722a8e439, 0x3477b1cc4620,
   0x31d6e1d86402, 0x34d87b55a830, 0x3568aaa0d63b, 0x3448b3194863]

def area0 : Nat := 0x97fe7ffb67c7bebefedb7d6f65bff33c7afb6fe65b17fd79f87fc1bbb6fc5aeb7feda7d6f65bff33e96bb49c12d16fc4ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34e7eb714651, 0x3487fb656439, 0x3197221cc211, 0x3568eb007206,
   0x34686a8cd461, 0x33a6caacc60e, 0x31d6021ce451, 0x1ab4209c15,
   0x353561c8b828, 0x3516e21c3405]

def area1 : Nat := 0x239ac67710d001239a0008000c43c000000239b8006008bdf14f60ac8dff5e72dfffffc4942521dfd1ef2eff2db317d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F402

namespace Seven.GateStar.Bank

theorem r001143141 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs141F.fits Hubs001N.sound Hubs143F.sound Hubs141F.sound true 1 Joint.F402.selected Joint.F402.complete

end Seven.GateStar.Bank
