module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs234FSound
public import Draft.Core.GateRowsData.Hubs353FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1049

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs353F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x129b923a08, 0x11d94d4608, 0x1194750410, 0x105af08208,
   0x102474e493, 0x1000e60a92, 0x1009058620, 0x1023321a10,
   0x1001c9c849, 0xd58d449, 0xc75a892, 0x10024a5c49]

def area0 : Nat := 0x3db7297d1967efefffeebffae

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1373b07292, 0x1164f98620, 0x101aee4a20, 0x11747a9c08,
   0x11ea0a7c10, 0x10122a0a93, 0x10fd5a0a93, 0x1003d4d4b3,
   0x1192ae4a20, 0x102d1a4a41, 0x101bf57682, 0x10328e7ccc]

def area1 : Nat := 0xa7b869dff181d1ddd7dc0001

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x100c76ac41, 0x1012ae3a82, 0x1059ca4abb, 0x1038e8d4b3,
   0x10722a0ab3]

def area2 : Nat := 0xa00509a35a4180d00e4c3478

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1049

namespace Seven.GateStar.Bank

theorem r004353234 : AllLabels ⟨0,0,4⟩ ⟨3,5,3⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs004N.fits Hubs353F.fits Hubs234F.fits Hubs004N.sound Hubs353F.sound Hubs234F.sound Joint.F1049.complete.read

end Seven.GateStar.Bank
