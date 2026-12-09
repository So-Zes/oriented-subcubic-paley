module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs102FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1013

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs140F.chart Hubs102F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x82a3ce4, 0xc815872, 0x8515a39, 0xc755872,
   0xca1caab, 0xb9ce639, 0xaac7400, 0x1008123a72,
   0x1034695600, 0xad47400, 0xcc8e800, 0xb90e639]

def area0 : Nat := 0xffff7ffd7bfdf7df5f7dfffff5ffc33f59fd32f6ffffdfffffffffffffffdf7fffffffff9fffffbfffffe33fb65fdfefff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x11a810e639, 0xb90e439, 0x10154dc839, 0x1190055872,
   0x1009695872, 0x101ab5c200, 0x11a818e639, 0x1008115a39,
   0x103cb9cc72, 0x1058a95a39, 0x10147808ab, 0x1020c9cc72]

def area1 : Nat := 0xfbc79abf6bf3ddf7df7dffffbdffdfff35dff7eb7f0430081badebbbf6bfadff3dfffffffbdffffffadefbfebff96b8081

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1012b8e639, 0x100c95caab, 0xd58e800, 0x1011d95a39,
   0x1020f55872, 0x118b987400, 0x1338f55872, 0x101006a672,
   0x101320e639, 0x119005cc72]

def area2 : Nat := 0xf9dbe7ef8fe90ff1eff3ffdfbe7ff4ff87af1cd24979c8000f5ff40ff5bfc2bf5afe7ff5ff00ff9efd7b75bc42075ff80e

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1013

namespace Seven.GateStar.Bank

theorem r004140102 : AllLabels ⟨0,0,4⟩ ⟨1,4,0⟩ ⟨1,0,2⟩ :=
  Masks.labels Hubs004N.fits Hubs140F.fits Hubs102F.fits Hubs004N.sound Hubs140F.sound Hubs102F.sound Joint.F1013.complete.read

end Seven.GateStar.Bank
