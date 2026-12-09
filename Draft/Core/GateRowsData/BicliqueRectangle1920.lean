module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs503FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1920

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs503F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x653117438c980b, 0xbcd5e89389201e0a, 0x66b2d862c12057, 0xcddf6f3711f4ca0b,
   0xc5de6ca4c15c780f, 0xcc626e7701f4ea0f, 0x6632174298fa71, 0xca53e7d3895c6c1e,
   0xd5298d14c240fe48, 0xcb60ef36995c3e0f, 0xc0d607d2b93c3c0d, 0xd2a42f3579f4e00b]

def area0 : Nat := 0x25f5c2ee5a9346c18f768f5e3

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6790258a40ae3c, 0x653104fa40761e, 0x66efb74308ec0b, 0x652f350218be1e,
   0xd15a6ba3e9c09e0f, 0xca5becd481948838, 0xd5228983e9201e02, 0xcf242d25315c480b,
   0xd1194a23395c160a]

def area1 : Nat := 0xa36400062e036980024058

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨5,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨5,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1920

namespace Seven.GateStar.Bank

theorem r013503544 : AllLabels ⟨0,1,3⟩ ⟨5,0,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs503F.fits Hubs544F.fits Hubs013N.sound Hubs503F.sound Hubs544F.sound true 0 Joint.F1920.selected Joint.F1920.complete

end Seven.GateStar.Bank
