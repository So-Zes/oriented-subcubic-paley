module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs141FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F133

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19d4593a64, 0x3198b3914830, 0x33a8eb215630, 0x301521c4c855,
   0x3446b228c208, 0x1a43710e32, 0x2d6451509a30, 0x2e6438c81004,
   0x348552747228, 0x2d45f2b0a228, 0x2dc511acc220, 0x34e8730cc836]

def area0 : Nat := 0xa5ad1eaa28effe02487ff7bfd6c1bee96bcdfacde7fbfffffe7bc128b2cfffb77d9fff3bf96d2aeec69cffbcdd4bfffdff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3466e26c5e23, 0x2d4602811451, 0x31653988a018, 0x348621acb611,
   0x34064274a630, 0x31a87350d430, 0x3528cb584c15, 0x164291145c,
   0x1ab4209c15, 0x3549d404e418, 0x351a59a8a218]

def area1 : Nat := 0x2949b6d025d96d897b83cc7ecef5c1d5dffec7b16dafe9a6100003fcca7e39e88c629ac7ff3ffdeee5b68d613f7437e36d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F133

namespace Seven.GateStar.Bank

theorem r001044141 : AllLabels ⟨0,0,1⟩ ⟨0,4,4⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs044F.fits Hubs141F.fits Hubs001N.sound Hubs044F.sound Hubs141F.sound true 1 Joint.F133.selected Joint.F133.complete

end Seven.GateStar.Bank
