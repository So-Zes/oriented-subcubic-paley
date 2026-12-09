module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs050FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F943

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs050F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb90e439, 0xd5a3aab]

def area0 : Nat := 0x3ffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : area0 = mask 98 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F943

namespace Seven.GateStar.Bank

theorem r004050210 : AllLabels ⟨0,0,4⟩ ⟨0,5,0⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs004N.fits Hubs050F.fits Hubs210F.fits Hubs004N.sound Hubs050F.sound Hubs210F.sound Joint.F943.complete.read

end Seven.GateStar.Bank
