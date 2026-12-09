module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs021FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1012

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs140F.chart Hubs021F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1011923ae4, 0x1008caac72, 0x1023215639, 0xb90e439,
   0xc755672, 0xd59c8ab, 0xd5a3a39, 0xc759e00,
   0xaac8000, 0xd590000, 0xc75c800, 0xd58e400]

def area0 : Nat := 0xfffffffffbffffffefffdfffbdffdfffdfffbffeffdffffff7efffdfffffff7fffffffffffffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xaac7200, 0x101821e472, 0x851d6ab, 0x1021568272,
   0x101880f239, 0x1013c97239, 0x100a39d6ab, 0xad61039,
   0xc756472]

def area1 : Nat := 0x3efabfa9ef5b5eb59fe1fadb6ffffdfd35cb4be92dbefc00097fe7bed4b7bdfb6dbe71f9325fee9cffff0003a6d158a5ff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1012

namespace Seven.GateStar.Bank

theorem r004140021 : AllLabels ⟨0,0,4⟩ ⟨1,4,0⟩ ⟨0,2,1⟩ :=
  Masks.labels Hubs004N.fits Hubs140F.fits Hubs021F.fits Hubs004N.sound Hubs140F.sound Hubs021F.sound Joint.F1012.complete.read

end Seven.GateStar.Bank
