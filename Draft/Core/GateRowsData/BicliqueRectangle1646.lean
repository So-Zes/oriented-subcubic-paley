module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs430FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1646

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs430F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x351a1b64e62b, 0x3537fb943409, 0x31a7f398b625, 0x1a9bfd5885,
   0x3518d2712e63, 0x3506f2b53e35, 0x1a8c79b2a7, 0x1a5c38e83d,
   0x18c318e62d, 0x1a9c49165b, 0x347852f55074, 0x31e8bb19508b]

def area0 : Nat := 0x5fff57f55677ff5f6f6fb14bcdff9ffe7ff9fdcdff9ffc52f5f7f5fdd7fd29b4a6f3bf067ffffdfff7ff86fdbfbfffc000067e1b597fe1bf12f65ff067e57f9ffe57fdffd6bfdbec5bff7fe7ff9ffcdff7ffffff16fcdff77fd7ffbfedfffbfec52f37fcdff9ffefff37fefff37fddffdfff7ff9ffc7ffbfeccff27e17ff5ffcbff2ffcdff14bddff7ffd7ff0ffddf927fccff37fefff16fe66337feeff37fddffddef77fbbfd559998c52f

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17f29cf829, 0x1953989429, 0x1873857c73, 0x3539bc60c65e,
   0x1a3c39ce74, 0x16f2d1165b, 0x189398cc1a, 0x1a3ab4ec2d,
   0x1a3bfd585f, 0x16aaa06a2d, 0x1a8364e853, 0x348631b87632]

def area1 : Nat := 0x231beff331c000fbfffff67fccc7331ccc79d7edcf842614f000327f000275ffdfd6ff9d7c5b4cffc00016d37ff77ffdff331f67f331c000b73f67f184ccc7331ccc70002dcf5bfe14f87ff7ff731e7ffffff7fff7fc8c6000000082629ffe7fd9ff37da1ff65fe5bdf7fe5bde5fc000d7fe098d7ff9ffd7fe1ffb7fe1ff86654ff77fedffe7fc5b453fe199d7ffdfff7fe1ff231a1ff8666199d3ff5ffe7fe1ff87fe09816d39ff86679ff

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a8bfd4e53, 0x1a5c48c63d, 0x1a9c51b229]

def area2 : Nat := 0x53414d000014d00000000cff0000eff33fc0000000aff33fc00014d0cff0000534000000000000000000000000000000000000000cff000000000000000000000000000014d000033fc0000000cff00000002bfc00014d05340000aff0000aff000000014d000014d0534000000000005340000fff0000000000053414d00002bfc5342bfc0003ffc000000000014d0aff0000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨4,3,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨4,3,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1646

namespace Seven.GateStar.Bank

theorem r012430510 : AllLabels ⟨0,1,2⟩ ⟨4,3,0⟩ ⟨5,1,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs430F.fits Hubs510F.fits Hubs012N.sound Hubs430F.sound Hubs510F.sound true 0 Joint.F1646.selected Joint.F1646.complete

end Seven.GateStar.Bank
