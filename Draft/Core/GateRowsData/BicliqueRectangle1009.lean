module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs453FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1009

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs134F.chart Hubs453F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc7674ab, 0xd58e439, 0xaad9039, 0xc755672,
   0x100c3d9039, 0x119320d6ab, 0x100c3eace4, 0x1013023a39,
   0x10253d5672, 0x100c899039, 0x10329d9039, 0x10a2f06472]

def area0 : Nat := 0xcff7fffffffde7fffffffeffbffffbff9fff3feedf5efdbf7e6f59d62fbdfefaeaf9cb6ff219f631fbef73fc8c22db1bff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x10343d9039, 0x101d3d5672, 0xc75c872, 0xd59c800,
   0xc747200, 0xaace400, 0x106a0c5439, 0x1123215672,
   0x10829dc839, 0x102454e439, 0x11e96d5600, 0xb915639]

def area1 : Nat := 0xdff76da9fff5e7dfdf3f7d76e7ffcffd5ad5fd76dbd6f67befefffdfffbf7ffffcfffffffbffffffff7fffdffffdffe7be

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x10a084d6ab, 0xd5a3aab, 0x1021395672, 0x120a9dc839,
   0x1073747200, 0x101084d6ab, 0xaac4672, 0xc745439,
   0xd58e400, 0xaac7200]

def area2 : Nat := 0x66dd3dbaf3cbdf0e7ddfdefee18a473ebff0001ffb2db0bfffdfff7ffdffe77fdfff7fffff71ff97ff7ff1cff7ffdf4bff

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1009

namespace Seven.GateStar.Bank

theorem r004134453 : AllLabels ⟨0,0,4⟩ ⟨1,3,4⟩ ⟨4,5,3⟩ :=
  Masks.labels Hubs004N.fits Hubs134F.fits Hubs453F.fits Hubs004N.sound Hubs134F.sound Hubs453F.sound Joint.F1009.complete.read

end Seven.GateStar.Bank
