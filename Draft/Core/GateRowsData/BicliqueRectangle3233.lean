module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs324FSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3233

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs324F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a41c82a07, 0x1924787232, 0x16e9c86408, 0x1520e4461c,
   0x180b90540e, 0x15cab4c831, 0x1ab43c7232, 0x175b405400,
   0x1472102a00, 0x16e9c8b800, 0xcce10c0, 0x180a5c2a00]

def area0 : Nat := 0x3ffffffff6fffffffbfdfefff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a43dc4600, 0x193a905400, 0x16eb5d0e03, 0x1439bcb805,
   0x1a0ae4c834]

def area1 : Nat := 0x2104b402414744351109

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F3233

namespace Seven.GateStar.Bank

theorem r233334324 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨3,2,4⟩ :=
  Masks.labels Hubs233N.fits Hubs334F.fits Hubs324F.fits Hubs233N.sound Hubs334F.sound Hubs324F.sound Joint.F3233.complete.read

end Seven.GateStar.Bank
