module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs345FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1026

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs345F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb91563e, 0xc75c872, 0xc747206,
   0xd5a3aab, 0xd59c803, 0xc6c7200, 0x18cb8ce401,
   0x1aa0e44005, 0x1aaaace406, 0xb915639, 0x16d9c41003]

def area0 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : area0 = mask 392 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F1026

namespace Seven.GateStar.Bank

theorem r004143345 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨3,4,5⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs345F.fits Hubs004N.sound Hubs143F.sound Hubs345F.sound Joint.F1026.complete.read

end Seven.GateStar.Bank
