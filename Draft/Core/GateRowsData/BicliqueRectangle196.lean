module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs053FSound
public import Draft.Core.GateRowsData.Hubs151FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F196

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs053F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x197c1dece34c9504214, 0xca9faf8781f8b621, 0xbd9b4cb51a650a0a, 0x17b3c5d2a6288a4441f,
   0x195489d4be37928481a, 0xd2d3c8d2d1305a1a, 0xd19f0e7701e0b614, 0x1a2a54d45a250681a0c,
   0x19ebed3c7135144922d, 0x17fbc19ca9461144220, 0x1a34aa40ea4aa448a1a, 0xca5ecbf351683411]

def area0 : Nat := 0x2d831fac9931330d2f55bd5a8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd1206f66d29d180a, 0xcca1ce96aa605201, 0x1a2471ccce419185c14, 0x16ca9d2a7a3c1404e14,
   0x1a3ca9e8f03796c4216, 0x1a6c4da8be250ec340d, 0x19033930511f0a42201, 0x194ae0ea6a228883402,
   0x19fbedc6d4418b41804, 0x1903557ea940968881a]

def area1 : Nat := 0x1800025b9241c0c00200053

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F196

namespace Seven.GateStar.Bank

theorem r001053151 : AllLabels ⟨0,0,1⟩ ⟨0,5,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs053F.fits Hubs151F.fits Hubs001N.sound Hubs053F.sound Hubs151F.sound true 1 Joint.F196.selected Joint.F196.complete

end Seven.GateStar.Bank
