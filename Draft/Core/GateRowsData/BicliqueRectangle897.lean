module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F897

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab2ec7208, 0xd58d449, 0xc75a892, 0x1ab4748203,
   0x1761c87200, 0x18ea8d0405, 0x1662ac6820, 0x186ae47810,
   0x1ab3f48239, 0x1721c89200, 0x192aac4001, 0x1722487200]

def area0 : Nat := 0xffff7fffffffffffefffdfffbfeffef7fffffffdbdffff75ffefffddffdfff6ff7ffbffff9ed0b6dffffce7ffbdbeebb3d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xbb12449, 0x1973d55604, 0x1ab3516607, 0x1a31c82c08,
   0x19f30c400b, 0x1933a9661c, 0x17c2ed0405, 0xc15d851,
   0x1a2a487800, 0x1599a88000, 0x19caa92400, 0x186ae42001]

def area1 : Nat := 0x704bdf70003cb3104012cd287555f6af49100013440001ca2edaba7efdbcf69ffeff6cc67ff6ffdb339fbdab8f7ef7cff7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x15da087201, 0x1619304002, 0x17e9045e02, 0x1ab4748202]

def area2 : Nat := 0x9a6d10c8a6b4038f7b3de8a6910cd30e29a8f7b50f9a6c0000000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F897

namespace Seven.GateStar.Bank

theorem r004011243 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨2,4,3⟩ :=
  Masks.labels Hubs004N.fits Hubs011F.fits Hubs243F.fits Hubs004N.sound Hubs011F.sound Hubs243F.sound Joint.F897.complete.read

end Seven.GateStar.Bank
