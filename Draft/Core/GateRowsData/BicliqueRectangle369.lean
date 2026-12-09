module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F369

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e5572ace655, 0x356763213a02, 0x33a8e9246404, 0x1571c87a04,
   0x356aab98f23b, 0x3528b1cc0401, 0x31d722acec04, 0x18db987202,
   0x3518eb016664, 0x2c84b1ac9c23, 0x34887ab4e408, 0x1ab461c274]

def area0 : Nat := 0xdfffdbffffe7ffb7ffffff5ee5bffefe53f5ffcd77ff7c3bf5ffbdbffffe5bfb7fffffffee5bfe6ff5bf5ffcd77ff7c7bf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18eb887604, 0x1a9461ca73, 0x356733907a10, 0x1a9b915202,
   0x1a846cec3d, 0x1a9b98e202]

def area1 : Nat := 0x252c5e002808032f96fc8348006020808a53f229e0310c5052d600e503c08151d16de8cf8006120c00053f229e54f4000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F369

namespace Seven.GateStar.Bank

theorem r001140441 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs441F.fits Hubs001N.sound Hubs140F.sound Hubs441F.sound true 1 Joint.F369.selected Joint.F369.complete

end Seven.GateStar.Bank
