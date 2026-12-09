module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs133FSound
public import Draft.Core.GateRowsData.Hubs453FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1085

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs133F.chart Hubs453F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x10221dba39, 0xb90e439, 0xc755672, 0x1013529039,
   0x100c75ba39, 0x100a569039]

def area0 : Nat := 0x3ffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : area0 = mask 98 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F1085

namespace Seven.GateStar.Bank

theorem r005133453 : AllLabels ⟨0,0,5⟩ ⟨1,3,3⟩ ⟨4,5,3⟩ :=
  Masks.labels Hubs005N.fits Hubs133F.fits Hubs453F.fits Hubs005N.sound Hubs133F.sound Hubs453F.sound Joint.F1085.complete.read

end Seven.GateStar.Bank
