module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs201FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1023

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs201F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0xcda2a9b, 0x19c988a203, 0x16a2806201, 0xaacd400,
   0x1518e45c01, 0x1a31c84802, 0x17eb902e04, 0x172228c231]

def area0 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc09a800]

def area1 : Nat := 0x804b42d802b445e10e0088063c2f0000000800a0188068000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1023

namespace Seven.GateStar.Bank

theorem r004143201 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨2,0,1⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs201F.fits Hubs004N.sound Hubs143F.sound Hubs201F.sound Joint.F1023.complete.read

end Seven.GateStar.Bank
