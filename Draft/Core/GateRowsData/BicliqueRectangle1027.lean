module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs354FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1027

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs354F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0xc747200, 0x1ab3902c03, 0x1559c84e05, 0x18e8e45806,
   0xaace400, 0x1559ac5c02, 0xd319039, 0xb5c722a]

def area0 : Nat := 0xfef7fdbffffffffffdffffffb7fffbfffff7ffffffffffffffefffdfffffff7ffffffffffffffffffffff7ffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc755672, 0x1438e45200, 0x1601c86402, 0xd58e400,
   0x1559701600, 0x1643087201, 0x1a7b207202, 0x1792ac7205,
   0x18e9c89c1b, 0x1721d87235]

def area1 : Nat := 0xe59d1fea7bcd62acefbef77e69bfe5aed6bc585a6804b09f6fddddf6e53df7efdafbcb7ffa1bfc93ff6f79cc20a54f49f6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1027

namespace Seven.GateStar.Bank

theorem r004143354 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨3,5,4⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs354F.fits Hubs004N.sound Hubs143F.sound Hubs354F.sound Joint.F1027.complete.read

end Seven.GateStar.Bank
