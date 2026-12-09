module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs413FSound
public import Draft.Core.GateRowsData.Hubs535FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2427

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs413F.chart Hubs535F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1963c8aa0e, 0x32b91970801f, 0x2f05ba006018, 0x33d5ba44541c,
   0x3336bac84013, 0x17d1e4aa1c, 0x32e4ca38d458, 0x308591bc200d,
   0x3233c1005018, 0x2f051a59221c, 0x2f8782cca247, 0x33d679606028]

def area0 : Nat := 0xfffffffde7f79fffbcfebf65bdefdefffefffafffffe7ffffb6bbf9b6f19ed2ae6afab000275a7b6afd3f6bffdf9e3bc97

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33d91b70fc55, 0x3235b9302a0e, 0x3469b3a87e07, 0x2fd7d1f89808,
   0x3267d3c8f268, 0x195bd16440, 0x33d7a160601c, 0x32c46a10b00e,
   0x32c62244fc55, 0x646f4589e88e40]

def area1 : Nat := 0xc00640a000000074a000084274020000c294424000042300b5ed7f4dfde6b6dbd2c000be7efdf7dc6fdba68ff9dfcfffff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2427

namespace Seven.GateStar.Bank

theorem r034413535 : AllLabels ⟨0,3,4⟩ ⟨4,1,3⟩ ⟨5,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs413F.fits Hubs535F.fits Hubs034N.sound Hubs413F.sound Hubs535F.sound true 1 Joint.F2427.selected Joint.F2427.complete

end Seven.GateStar.Bank
