module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F577

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1499a87618, 0x17a9447028, 0x1933507030, 0x17ea287a2d,
   0x1a33d1463c, 0x1a31d46218, 0x1519e85002, 0x16a1446001,
   0x1a2478b61a, 0x1a3378be28, 0x170ab0d235, 0xcb9a851]

def area0 : Nat := 0x3ffffffffffffffffdfffff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17abb06218, 0x176270cc18]

def area1 : Nat := 0x860000080

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F577

namespace Seven.GateStar.Bank

theorem r002013510 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨5,1,0⟩ :=
  Masks.labels Hubs002N.fits Hubs013F.fits Hubs510F.fits Hubs002N.sound Hubs013F.sound Hubs510F.sound Joint.F577.complete.read

end Seven.GateStar.Bank
