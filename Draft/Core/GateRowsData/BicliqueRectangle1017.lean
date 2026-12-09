module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1017

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs140F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb90e439, 0xd5a3aab, 0xd5a3a39, 0xc755672,
   0xd59c8ab, 0xaac7200, 0xc75c872, 0x1a7c555616,
   0x1ab1c81002, 0xc756a62, 0xd58e400, 0xb90f861]

def area0 : Nat := 0x7ffefffffffbffffefffdffffdffdfffffffbfeff7ffffffffffffffffffff7fffffffffffffffffffffffffefffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab28c7208, 0xbe58672, 0xd39c894, 0xd58e439,
   0xca21a39, 0x16a1680200, 0x18aaac3608, 0x19f474e40f]

def area1 : Nat := 0xbfdbabfdef3ddff59fedfedf3a0e77fbb7efffffdefcfbfff32c888352d58cef1874956140411d2f5858f3fe105000088b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1017

namespace Seven.GateStar.Bank

theorem r004140210 : AllLabels ⟨0,0,4⟩ ⟨1,4,0⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs004N.fits Hubs140F.fits Hubs210F.fits Hubs004N.sound Hubs140F.sound Hubs210F.sound Joint.F1017.complete.read

end Seven.GateStar.Bank
