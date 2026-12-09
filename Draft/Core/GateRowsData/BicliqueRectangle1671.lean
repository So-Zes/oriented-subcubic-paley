module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs035FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1671

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs035F.chart Hubs543F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1622986208, 0xcba0ab3, 0x1761a0200c, 0x19f415820b,
   0xbd0f459, 0x149124400d, 0x1931949210, 0x1974317616,
   0x1a5495660b, 0x194c086c20, 0x149a486e16, 0x17da986808]

def area0 : Nat := 0x3fdfdfbfffdf7f3f67dd2deff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x159964580b, 0x19aa40b20b, 0x159964360f, 0x189ba0f40f,
   0x1490d01a08, 0x1971e84e0d, 0x17aa48920d, 0x1761a0920f,
   0x179a6c6e10, 0x17a1642e16, 0x1971e83c18, 0x17a278901e]

def area1 : Nat := 0x6bff035825aeedfdebd2579

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1689106220]

def area2 : Nat := 0x6c00100000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1671

namespace Seven.GateStar.Bank

theorem r013035543 : AllLabels ⟨0,1,3⟩ ⟨0,3,5⟩ ⟨5,4,3⟩ :=
  Masks.labels Hubs013N.fits Hubs035F.fits Hubs543F.fits Hubs013N.sound Hubs035F.sound Hubs543F.sound Joint.F1671.complete.read

end Seven.GateStar.Bank
