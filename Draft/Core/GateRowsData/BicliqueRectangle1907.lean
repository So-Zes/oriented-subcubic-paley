module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs135FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1907

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs443F.chart Hubs135F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19b3f4600a, 0x16a168a228, 0x1a7370c246, 0x1a732d4050,
   0x1a21bcb628, 0x1519344813, 0x1a74552665, 0x1803c1ae30,
   0x157298c451, 0x16e1c0d25d, 0x189b0d0c71, 0x1a7431782e]

def area0 : Nat := 0xd5fe5cf977d5fd9fef5af8c2e59fd7ff5bfdfff5ef9fbd5e7f7bcdcb3ffc98f2fec5b77ffcfff1ff4dbbff7dddf7fbedeb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x151220c050, 0x1a7389b69e, 0x19b4720036, 0x17eb485c1e]

def area1 : Nat := 0x136c000b0ce8030000000b3ac00092c40000002c23b08e80b40040000001451db7e29a88294418a6b0d68a680008829471

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1907

namespace Seven.GateStar.Bank

theorem r013443135 : AllLabels ⟨0,1,3⟩ ⟨4,4,3⟩ ⟨1,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs443F.fits Hubs135F.fits Hubs013N.sound Hubs443F.sound Hubs135F.sound true 1 Joint.F1907.selected Joint.F1907.complete

end Seven.GateStar.Bank
