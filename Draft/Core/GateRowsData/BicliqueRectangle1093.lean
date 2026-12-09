module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs343FSound
public import Draft.Core.GateRowsData.Hubs513FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1093

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs343F.chart Hubs513F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17c3c86417, 0x17d2789004, 0x195b20f224, 0x1949d0802e,
   0x167a607c17, 0x14c990aa2e, 0x155a386c27, 0x1a54913c01,
   0x155a991216, 0x1a2b69402c, 0x189bacca01, 0x18834d1e02]

def area0 : Nat := 0x3f7ffffff73ffff6dfc77eb37

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17d2789003, 0x167ae4ba20, 0x1812988024, 0x335611b42001,
   0x16fb089e04, 0x1a54853c05, 0x165200ba0f, 0x1a63c88017,
   0x182a386c27, 0x181298ba27, 0x18e37d045d, 0x17cb7d2c5d]

def area1 : Nat := 0x208e94a66ef0000b28b887ceb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1093

namespace Seven.GateStar.Bank

theorem r005343513 : AllLabels ⟨0,0,5⟩ ⟨3,4,3⟩ ⟨5,1,3⟩ :=
  Masks.labels Hubs005N.fits Hubs343F.fits Hubs513F.fits Hubs005N.sound Hubs343F.sound Hubs513F.sound Joint.F1093.complete.read

end Seven.GateStar.Bank
