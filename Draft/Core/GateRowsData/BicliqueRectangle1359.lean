module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs304FSound
public import Draft.Core.GateRowsData.Hubs411FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1359

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs304F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨28,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x32c76b389212, 0x33b792ec3810, 0x32c411642a0e, 0x3245ca908e20,
   0x1762489210, 0x2fa4912c8a1d, 0x2fa661e4540e, 0x33382b756c87,
   0x348a0ae51c08, 0x341843b84007, 0x2ec4b23d0609, 0x2eb50a551c08]

def area0 : Nat := 0xfffcfff1ffffffb7ffffffffedffdffedfffffcfff1ffcbfef7be77b9b6e7ff94fddf7fffe7bb77dd9ef94fe6db1fec1a8

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3419221c2008, 0x32e843c9667a, 0x2f467a5c8e10, 0x32575b58921c,
   0x18fbacf40f, 0x33c843c97610]

def area1 : Nat := 0x525400000014955254000000000000000005254000000149592964a50dc04a48a7a29f9afe29e886c4a4929637b0dc26bf

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1359

namespace Seven.GateStar.Bank

theorem r011304411 : AllLabels ⟨0,1,1⟩ ⟨3,0,4⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs304F.fits Hubs411F.fits Hubs011N.sound Hubs304F.sound Hubs411F.sound true 2 Joint.F1359.selected Joint.F1359.complete

end Seven.GateStar.Bank
