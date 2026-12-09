module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs130FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1077

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs130F.chart Hubs120F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x100b3e8280, 0x1008ba5840, 0x1022017240, 0x133239f447,
   0x10133d2c40, 0x1008952c40, 0x1008665880, 0x11a8257240,
   0x100bed0055, 0x10127a4847, 0x102b3d1c55, 0x102b3cf255]

def area0 : Nat := 0x18401fd37fe8e6b3fefffbfbf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x100ca5e440, 0x119259e447, 0x1199e65855, 0x10087a5855,
   0x132484f255, 0x12127a4847, 0x1644a51c55, 0x10b82d2c8e,
   0x102239f440, 0x1024a5e440, 0x10082df447, 0x10085de496]

def area1 : Nat := 0x33cbfcaecf1dfbdc2149044d4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x101091f479, 0x100bc9f479, 0x1008ba5855, 0xbc8f255]

def area2 : Nat := 0xf7d3df40003df40000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1077

namespace Seven.GateStar.Bank

theorem r005130120 : AllLabels ⟨0,0,5⟩ ⟨1,3,0⟩ ⟨1,2,0⟩ :=
  Masks.labels Hubs005N.fits Hubs130F.fits Hubs120F.fits Hubs005N.sound Hubs130F.sound Hubs120F.sound Joint.F1077.complete.read

end Seven.GateStar.Bank
