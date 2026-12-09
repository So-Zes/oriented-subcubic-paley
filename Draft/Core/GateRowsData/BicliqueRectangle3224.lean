module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs051FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3224

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs051F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18ebc8f208, 0x15ca387231, 0x1809543804, 0xd5a02eb,
   0x1ab43caa10, 0x155a1cb839, 0x19211c2800, 0x1a42e01c04,
   0x16411c3800, 0x1902900e02, 0x1521e40a00, 0x1759901c00]

def area0 : Nat := 0x3ffffef7defb377ffffff7f6d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a41c8aa07, 0x1642c88e3b, 0x18411c0600, 0x1470c80e00,
   0x1842380e00, 0x19991c3800, 0x1642383800, 0x1a7c915601,
   0x18e9c83803, 0x19e4043803, 0x1a7c908e31]

def area1 : Nat := 0x2b0698fe33fcfc00029a8aba

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F3224

namespace Seven.GateStar.Bank

theorem r233334051 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨0,5,1⟩ :=
  Masks.labels Hubs233N.fits Hubs334F.fits Hubs051F.fits Hubs233N.sound Hubs334F.sound Hubs051F.sound Joint.F3224.complete.read

end Seven.GateStar.Bank
