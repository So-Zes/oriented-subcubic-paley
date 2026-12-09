module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1015

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs140F.chart Hubs120F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1021923ae4, 0x1010caac72, 0x100b215639, 0xb90e439,
   0xc755672, 0xd59c8ab, 0xd5a3a39, 0xc759e00,
   0xaac8000, 0xd590000, 0xc75c800, 0xd58e400]

def area0 : Nat := 0xfffffffffbffffffefffdfffbdffdfffdf7fbffedfdefffff7efffdfffffff7fffffffffffffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xaac7200, 0x132059e472, 0x100c95d6ab, 0x89e8272,
   0x11909cf239, 0x8b17239, 0xd59d6ab, 0xd161039,
   0xc096472]

def area1 : Nat := 0x3ff2bfb8efdbef37bda7f2dbeb7f6ffcbfe2ff0b6f2ffcbfcd3fe6bec017adea2fbef7e9320dee9cfade12dbeff00034ff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1015

namespace Seven.GateStar.Bank

theorem r004140120 : AllLabels ⟨0,0,4⟩ ⟨1,4,0⟩ ⟨1,2,0⟩ :=
  Masks.labels Hubs004N.fits Hubs140F.fits Hubs120F.fits Hubs004N.sound Hubs140F.sound Hubs120F.sound Joint.F1015.complete.read

end Seven.GateStar.Bank
