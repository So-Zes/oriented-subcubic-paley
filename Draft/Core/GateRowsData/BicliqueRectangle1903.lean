module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs434FSound
public import Draft.Core.GateRowsData.Hubs505FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1903

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs434F.chart Hubs505F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69d0e5f194280a, 0x66cda61ad4dc5b, 0x5e2c54e2147036, 0x670d938194b433,
   0x67f1586af56014, 0x5f27c288c44a22, 0x693207f3542e0a, 0x34d73298ee17,
   0x33581378a82c, 0x32887354ec2b, 0x3467fa991817, 0x31066af8cc11]

def area0 : Nat := 0x914500000005fe00012ffe4b90041142da7cb7d1cce6bf5ff00005200433841494961e30e4a1ac0352405dfc818b5ffd7d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3388bb351a46, 0x68b0e2d0ec5824, 0x6711286bb9c08b, 0x3326aaf8d217,
   0x2ff6cb5cfe35, 0x697106baf93463, 0x622f1318d81801, 0x3477fb6d1246,
   0x3006f34d6054, 0x6a14597c814e1a, 0x2f96ca6c6822, 0x33f86355608a]

def area1 : Nat := 0xe8cc0000002a7f0000c28597c00070b52191080800795ea33880800423893f721028fbc94ea6aafeb2d9a7680048a08082

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34585bb87a2e, 0x5e2cd53988a01a, 0x68f1875349125d, 0x32f903718253,
   0x30072a54ca16, 0x34483bb9166d, 0x34d6aa98ee17, 0x337632811a4a,
   0x650d4621685611, 0x68f1063230c411, 0x68f04449d8ba3b]

def area2 : Nat := 0x27e984c000100d0002182420110d000084065eb9e240238cf000010400027dcc34812416523de45105104348184430a30c

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1903

namespace Seven.GateStar.Bank

theorem r013434505 : AllLabels ⟨0,1,3⟩ ⟨4,3,4⟩ ⟨5,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs434F.fits Hubs505F.fits Hubs013N.sound Hubs434F.sound Hubs505F.sound true 0 Joint.F1903.selected Joint.F1903.complete

end Seven.GateStar.Bank
