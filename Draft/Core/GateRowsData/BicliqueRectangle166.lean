module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs050FSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F166

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs050F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a51c419547c03, 0x638ce549e4ea06, 0x5ecf3591182c14, 0x666f9662bcf401,
   0xd523aee5515c421c, 0x666954615c5821, 0x658f67938cf85a, 0x67f0b78ae02611,
   0xbd9d2ce401f07801, 0xd492a83200f00a03, 0xd5606eb551f41407, 0xd5632cc65ac8e414]

def area0 : Nat := 0x5991f2f589962408d048cd88

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd5a40e24b0f02610, 0x6ab07712c95c38, 0x63cf25c2488808, 0x6a720689e49220,
   0x642b53a9449808, 0x5f2e357238aa00, 0x626f6672f0f872, 0x5e2a44a9f0a608,
   0x6a905672a9065a, 0xca9c48d419688004]

def area1 : Nat := 0x1a000001200085625360013

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F166

namespace Seven.GateStar.Bank

theorem r001050412 : AllLabels ⟨0,0,1⟩ ⟨0,5,0⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs050F.fits Hubs412F.fits Hubs001N.sound Hubs050F.sound Hubs412F.sound true 1 Joint.F166.selected Joint.F166.complete

end Seven.GateStar.Bank
