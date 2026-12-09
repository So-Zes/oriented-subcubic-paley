module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F979

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs110F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab2ec7208, 0x1ab4152631, 0x19f4742004, 0xbb12449,
   0x192aac4001, 0x197248ee00, 0x186aece439, 0x1ab3f48239,
   0xc15666a, 0x1a74901002, 0xcba0a51, 0x1619044003]

def area0 : Nat := 0xfffffffffffffffffffffffffff7fefffffffffffffffbff9ffffdb7fffffffffffbfffffffffce5ffffffffffbfff7db3

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a72082008, 0x18ea8d0432, 0x1622cce449, 0xaccd449,
   0x181acd2400, 0x1973d55604, 0x1762487231, 0x17eaed0432,
   0x182acd2437]

def area1 : Nat := 0xf115bced435bca9e2bfcf531a78ed925dc2ed24000d105bceffffffebfffffeeebbffffffdbaefffffef7253ff4eb7bf4e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F979

namespace Seven.GateStar.Bank

theorem r004110243 : AllLabels ⟨0,0,4⟩ ⟨1,1,0⟩ ⟨2,4,3⟩ :=
  Masks.labels Hubs004N.fits Hubs110F.fits Hubs243F.fits Hubs004N.sound Hubs110F.sound Hubs243F.sound Joint.F979.complete.read

end Seven.GateStar.Bank
