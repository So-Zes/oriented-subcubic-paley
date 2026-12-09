module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs050FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F941

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs050F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1722ace439, 0x1ab475c8ab, 0x1ab474e439]

def area0 : Nat := 0x3ffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : area0 = mask 98 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F941

namespace Seven.GateStar.Bank

theorem r004050111 : AllLabels ⟨0,0,4⟩ ⟨0,5,0⟩ ⟨1,1,1⟩ :=
  Masks.labels Hubs004N.fits Hubs050F.fits Hubs111F.fits Hubs004N.sound Hubs050F.sound Hubs111F.sound Joint.F941.complete.read

end Seven.GateStar.Bank
