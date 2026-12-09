module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1024

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0xcda2a9b, 0x16e1a8c400, 0x1ab3906a05, 0x18e98c7203,
   0x1632ace406, 0x16a2706213, 0xaacd400]

def area0 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : area0 = mask 392 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F1024

namespace Seven.GateStar.Bank

theorem r004143210 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs210F.fits Hubs004N.sound Hubs143F.sound Hubs210F.sound Joint.F1024.complete.read

end Seven.GateStar.Bank
