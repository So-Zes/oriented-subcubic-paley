module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs201FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1016

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs140F.chart Hubs201F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb90e439, 0xd5a3aab, 0xd5a3a39, 0xc755672,
   0xd59c8ab, 0xaac7200, 0xc75c872, 0x1558e4400b,
   0xc555668, 0xd58e400, 0xc75c800, 0xd58e439]

def area0 : Nat := 0x7ffefffffffbefffefffdfffffffdfffbfffbffeffdfffffffffffdfffbffffffefffdffffffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a73906801, 0x164b0ce404, 0x16d9a87600, 0x1869a07202,
   0x1a31c84806, 0xa98a200, 0xb7d1439, 0x1518e45c03]

def area1 : Nat := 0x9cd980654f1d56f5dbe5e75db826757bf7e9dd9f5e75d80000002821f1dfcd7d03f003800fc7df1cd451c01800000028b3

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1016

namespace Seven.GateStar.Bank

theorem r004140201 : AllLabels ⟨0,0,4⟩ ⟨1,4,0⟩ ⟨2,0,1⟩ :=
  Masks.labels Hubs004N.fits Hubs140F.fits Hubs201F.fits Hubs004N.sound Hubs140F.sound Hubs201F.sound Joint.F1016.complete.read

end Seven.GateStar.Bank
