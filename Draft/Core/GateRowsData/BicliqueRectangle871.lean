module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs340FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F871

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs340F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1971e8a201, 0x1681b06618, 0x162a707a2d, 0x1599a83212,
   0x3518d270c604, 0x1932107828, 0x1a3250d408, 0x1499087a30,
   0x18d350c418, 0x17a9246228, 0x19c1cc6629, 0x16a1e8b209]

def area0 : Nat := 0x3fffdf7ffffdbff6fef7fff1f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x351892b08435, 0x19b0c45601, 0x17e9646001, 0x1829846a08,
   0x16e294c20a, 0x17e9485010, 0x159a286610, 0x1952147a1a,
   0x1931a88428, 0x16c1988430]

def area1 : Nat := 0x2c226498802349dd7759734f1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F871

namespace Seven.GateStar.Bank

theorem r002340510 : AllLabels ⟨0,0,2⟩ ⟨3,4,0⟩ ⟨5,1,0⟩ :=
  Masks.labels Hubs002N.fits Hubs340F.fits Hubs510F.fits Hubs002N.sound Hubs340F.sound Hubs510F.sound Joint.F871.complete.read

end Seven.GateStar.Bank
