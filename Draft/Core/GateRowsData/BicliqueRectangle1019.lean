module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs021FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1019

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs021F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd5a3aab, 0x104016ace4, 0x10800e3a39, 0x1050195672,
   0xd58e439, 0xb915639, 0xc75c872, 0xa51e472,
   0x9690000, 0xaac8000, 0x9f19e00, 0x10ac659e00]

def area0 : Nat := 0xfefffffbfffff7fffffffffffffffbffffff7fffffffffffffff7fffefbffefffefffdfffbffffffffeefffebfafffbfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x103aa88000, 0x1075510000, 0xb90f239, 0x1033ae8272,
   0xbc48000, 0x1008f9e472, 0xd590000, 0xaace400,
   0xc747200, 0x106c207200, 0x101155c8ab, 0xbe4f239]

def area1 : Nat := 0xedb22dae03eb8e2ac7b57dda7a9bed3c000e99e258008229af1cfd2ef4b7755f9cf75df5f7d2fdd77f7ff9cff7fd4f4000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x103ac8e439, 0x1018715672, 0xad61039]

def area2 : Nat := 0x445409292650d6c41d4d2d6e609a431f5d70003499c4b5050

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1019

namespace Seven.GateStar.Bank

theorem r004143021 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨0,2,1⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs021F.fits Hubs004N.sound Hubs143F.sound Hubs021F.sound Joint.F1019.complete.read

end Seven.GateStar.Bank
