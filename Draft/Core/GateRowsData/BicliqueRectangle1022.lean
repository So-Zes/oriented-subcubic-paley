module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1022

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs120F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd5a3aab, 0x10082eace4, 0x10103e3a39, 0x1020795672,
   0xd58e439, 0xb915639, 0xc75c872, 0xb24f239,
   0x8b17239, 0x8d1e472, 0x132059e472, 0x89e8272]

def area0 : Nat := 0xfffffffefbfff7ffefbfdffffffffffdffffffebffffffffffefffdfafbfff73fedbfdfffa7ffebfdbff77febff3ffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x101b924839, 0x11909cf239, 0xd590000, 0xaac8000,
   0xc759e00, 0x100a999e00, 0x1015148000, 0x100c090000,
   0x100a397239, 0x100d04e439, 0x102bad5672, 0x1022397239]

def area1 : Nat := 0xad91b5abcf4862b4dfe5ba5a6f2fb96e863e09d65904b0000f1cb52ef4b765cf98f7592dfbd2fdd77f6ef9cff7afdf0000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x11ec207200, 0x101155c8ab, 0x103ac8e439, 0x1010715672,
   0xd161039]

def area2 : Nat := 0x4100008006308000435089220018d240000002258000000046578da92e50d6e61d4d6d6f6cbb431fdd712d34bdc4350d6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1022

namespace Seven.GateStar.Bank

theorem r004143120 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨1,2,0⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs120F.fits Hubs004N.sound Hubs143F.sound Hubs120F.sound Joint.F1022.complete.read

end Seven.GateStar.Bank
