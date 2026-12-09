module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs234FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1089

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs343F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb913659, 0x1012129c08, 0x10226e1a10, 0x1011656608,
   0x101a0a9c08, 0x1021ea5c10, 0x1033321a10, 0x100bd20a20,
   0x1171c96608, 0x1009058620, 0x139061e841, 0xcb86041]

def area0 : Nat := 0x3719e107739dcafd6df9affff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1095597608, 0x10ec767c10, 0x104aae4a20, 0x104aacb208,
   0x132208b208, 0x1023d23a08, 0x109558f410, 0x102bd20a20,
   0x11caccf410, 0x11ca3d9820]

def area1 : Nat := 0x3fffbefd8c67fdf6fbd7f4000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1089

namespace Seven.GateStar.Bank

theorem r005343234 : AllLabels ⟨0,0,5⟩ ⟨3,4,3⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs005N.fits Hubs343F.fits Hubs234F.fits Hubs005N.sound Hubs343F.sound Hubs234F.sound Joint.F1089.complete.read

end Seven.GateStar.Bank
