module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2625

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs433F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x682f678228a214, 0x69f234a9e0280a, 0x662da63b00fe4c, 0x6752a9021c3e0d,
   0xca22cdf60228c243, 0xc81baa643944500a, 0x646d45e1e0500a, 0x69f0466a44ba37,
   0xcfe04d4439706021, 0x62c94472188a28, 0x66d2059288c84a, 0x61eea58a24ce43]

def area0 : Nat := 0x249b162c4bb16bc487822c59b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67f2074a0c280a, 0x66cf95b9e0600a, 0x67efd74a50fe14, 0x602b83c190be14,
   0x691206d960640a, 0xcce46c83f9ac6011]

def area1 : Nat := 0x500040010000021181480000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2625

namespace Seven.GateStar.Bank

theorem r035433124 : AllLabels ⟨0,3,5⟩ ⟨4,3,3⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs433F.fits Hubs124F.fits Hubs035N.sound Hubs433F.sound Hubs124F.sound true 0 Joint.F2625.selected Joint.F2625.complete

end Seven.GateStar.Bank
