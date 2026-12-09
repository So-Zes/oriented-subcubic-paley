module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs233FSound
public import Draft.Core.GateRowsData.Hubs354FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1039

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs233F.chart Hubs354F.chart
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

end Seven.GateStar.Joint.F1039

namespace Seven.GateStar.Bank

theorem r004233354 : AllLabels ⟨0,0,4⟩ ⟨2,3,3⟩ ⟨3,5,4⟩ :=
  Masks.labels Hubs004N.fits Hubs233F.fits Hubs354F.fits Hubs004N.sound Hubs233F.sound Hubs354F.sound Joint.F1039.complete.read

end Seven.GateStar.Bank
