module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs353FSound
public import Draft.Core.GateRowsData.Hubs504FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1051

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs353F.chart Hubs504F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x175b091c16, 0x199c20a001, 0x195324d017, 0x189a79020e,
   0x14a9a06824, 0x18e35d0016, 0x16f9b4ba08, 0x1531bc7016,
   0x17e36d101a, 0x1811406e27, 0x1a0a246801, 0x1841404e03]

def area0 : Nat := 0x2fdb7a340df53f5c8d769d8f9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1509e0c003, 0x164ae4ba04, 0x1881b4ba0f, 0x169ae4ba14,
   0x1a63049e17, 0x18a1b8aa17, 0x181218a01a, 0x161224aa1e,
   0x19a1bc6e27, 0x19aa78c027, 0x189b7d3c2c, 0x16da98de2d]

def area1 : Nat := 0x28003552f44bc887648b2014e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1821b4682e, 0x189b7d4203, 0x1a0a249e05, 0x162279100e,
   0x16b9f86a16, 0x1a61a0c017, 0x19aa786e1c, 0x19cbc89024,
   0x1863c8da24, 0x1378fc6a27, 0x16598ca02c, 0x1a2b5ce02c]

def area2 : Nat := 0x1800928b26700e3016804ae81

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x195c306a2e, 0x164a89365d]

def area3 : Nat := 0x36200200000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1051

namespace Seven.GateStar.Bank

theorem r004353504 : AllLabels ⟨0,0,4⟩ ⟨3,5,3⟩ ⟨5,0,4⟩ :=
  Masks.labels Hubs004N.fits Hubs353F.fits Hubs504F.fits Hubs004N.sound Hubs353F.sound Hubs504F.sound Joint.F1051.complete.read

end Seven.GateStar.Bank
