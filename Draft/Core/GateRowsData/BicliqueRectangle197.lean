module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs053FSound
public import Draft.Core.GateRowsData.Hubs204FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F197

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs053F.chart Hubs204F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x15187dae3c, 0x100a21c460, 0x1019c5be60, 0x10137c7888,
   0x11e510de16, 0x11c401ae2c, 0x138288a027, 0x101b82aa16,
   0x1008e2362c, 0x1011c15c27, 0x10199e26c1, 0x132814790c]

def area0 : Nat := 0x3408fb037fbfcfff9d2e8a84d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x118b4a362c, 0x11a1355c27, 0x1309a6aa16, 0x100addc460,
   0x10114d8288, 0x1019ba94df, 0x10438c7ca6, 0x106450e2c1,
   0x102221c460, 0x100b7c7888, 0x17114d7e88, 0x101c71c460]

def area1 : Nat := 0x5e009d55341414deffffa

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1032215260, 0x131288a027, 0x14d9c0a027, 0x1510e1ae2c,
   0x118c01ae2c, 0x17fb80de16, 0x103471c460, 0x106a215260,
   0x1081c5be60, 0x1029c6a834, 0x101b8a3268, 0x1763651234]

def area2 : Nat := 0x3bffd9ff5f9fe000e347ce980

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F197

namespace Seven.GateStar.Bank

theorem r001053204 : AllLabels ⟨0,0,1⟩ ⟨0,5,3⟩ ⟨2,0,4⟩ :=
  Masks.labels Hubs001N.fits Hubs053F.fits Hubs204F.fits Hubs001N.sound Hubs053F.sound Hubs204F.sound Joint.F197.complete.read

end Seven.GateStar.Bank
