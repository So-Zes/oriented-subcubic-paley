module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs250FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F412

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs250F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3336e1c46003, 0x2fd712a51406, 0x3547d2c9143c, 0x35465aa94e71,
   0x2b2450f03005, 0x3468e1c4c203, 0x3338cb712c71, 0x3368cb2d0606,
   0x33f8e38cea3e, 0x3468cb515406, 0x32c843895461, 0x66ce3450fc7c3b]

def area0 : Nat := 0xf7da7fb525feffd29f4bffbfe251d2da71ed6fc000fbdfffed6da7fb4057fffc01e597e9fe251c08a71ec67e105e9dfffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3528dc408018, 0x6731b8d3897e0d, 0x3547d388fc38, 0x3288e3895c70,
   0x31c612b90030, 0x3548db10e218, 0x3546e254e20d, 0x308711845c06,
   0x3528dab87014, 0x3558db81520a, 0x3418e2007830, 0x354672dd0605]

def area1 : Nat := 0x1594f3f5c759463005f593de145100008007d64ff62f7a10f7790ffa5665de41cc5e7d7fd577940109a43fa0df657f0000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x35283389543c]

def area2 : Nat := 0x8000840080000000000000000000000000004000100d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F412

namespace Seven.GateStar.Bank

theorem r001143250 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨2,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs250F.fits Hubs001N.sound Hubs143F.sound Hubs250F.sound true 0 Joint.F412.selected Joint.F412.complete

end Seven.GateStar.Bank
