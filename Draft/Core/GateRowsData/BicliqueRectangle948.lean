module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs053FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F948

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs053F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x16a2706213, 0x167228a20d, 0x1a73193605, 0x131988a21a,
   0x1a5c561aa3, 0x16a0d46229, 0xd19faa3, 0x16e1b86201,
   0x1a726cbe01, 0x1a726cbe03, 0x1a5bf54602, 0x19b3f4400a]

def area0 : Nat := 0x3f9ffffffeffffdaefffffefb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x167228a20f, 0x1a326c2810, 0x1a74554617, 0x16a1b87631,
   0x178a287631, 0x16e2487631, 0x16a2289237, 0x16a988a238]

def area1 : Nat := 0x1e78018003dfbfb5fb5182dee

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F948

namespace Seven.GateStar.Bank

theorem r004053210 : AllLabels ⟨0,0,4⟩ ⟨0,5,3⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs004N.fits Hubs053F.fits Hubs210F.fits Hubs004N.sound Hubs053F.sound Hubs210F.sound Joint.F948.complete.read

end Seven.GateStar.Bank
