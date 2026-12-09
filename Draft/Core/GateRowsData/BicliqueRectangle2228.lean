module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs403FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2228

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs403F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6770979a18ae1e, 0x652f3502189a1e, 0xced528d4215c2411, 0xcc23d09742d07e2e,
   0xc7dd2983f9f43a03, 0x606e850204b02f, 0x676ed4c2349a12, 0x66109742d0ee2f,
   0x662fb74298ca09, 0x6530973b08941e, 0xced788d431282409, 0xcfda4b6479144209]

def area0 : Nat := 0x50cdf6104fd3df7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x63edb5a1f4ae0b, 0x5f6b44695c7e0b, 0x6532079ad8f61e, 0x672fb7798cae0b,
   0x6571c77abcda42, 0x656ef632bcf642, 0xc19f6ef41908700b, 0xd55f6ef419ec8a42,
   0xd1200ef5b1f0843e]

def area1 : Nat := 0xb28a00116c2083

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨4,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨4,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2228

namespace Seven.GateStar.Bank

theorem r023403544 : AllLabels ⟨0,2,3⟩ ⟨4,0,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs403F.fits Hubs544F.fits Hubs023N.sound Hubs403F.sound Hubs544F.sound false 1 Joint.F2228.selected Joint.F2228.complete

end Seven.GateStar.Bank
