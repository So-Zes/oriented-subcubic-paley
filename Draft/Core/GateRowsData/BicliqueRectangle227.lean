module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs153FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F227

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs153F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a346d1411, 0x16e114780c, 0x1a5c80d44a, 0x19541cee3e,
   0x17eaa91422, 0x1673211422, 0x17b365463e, 0x1a03c5a8b5,
   0x16aa0cc23c, 0x19546d466a, 0x1943b9608e, 0x18dc554e77]

def area0 : Nat := 0xb2a9651f39fff3fb7fffffff76d7b0ebfd5ffe85f0ffbfff3bebf755f09fff729c6f7dfffd864bceffd5ffbc5b0fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x197be5d654, 0x15e1949422, 0x17ea544405, 0x1952311414,
   0x195420f811, 0x1aacd9fe54]

def area1 : Nat := 0xce7f10dff767ac8a6b11d8ee800000027bede7f12dab6b10d8a497f021027ac8a499c68ed800002127b68a48124ab48000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F227

namespace Seven.GateStar.Bank

theorem r001113153 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨1,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs153F.fits Hubs001N.sound Hubs113F.sound Hubs153F.sound true 0 Joint.F227.selected Joint.F227.complete

end Seven.GateStar.Bank
