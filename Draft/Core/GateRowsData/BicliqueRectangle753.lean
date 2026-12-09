module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs130FSound
public import Draft.Core.GateRowsData.Hubs451FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F753

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs130F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6910176b14e825, 0x6751a6ea10d852, 0xcea3cad1d8b82203, 0x5ba9f4b9cc6623,
   0x690a447998742b, 0x66b188b2b0c85c, 0x602e15212c6619, 0x689013b0c8481c,
   0xc25ca9e2a8702e02, 0x6a1176b0c84a1d, 0x674ad378ec5c11, 0x690eb65218742a]

def area0 : Nat := 0x1a6434c0000fffc000fff7ffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x604d856998ac50, 0xca5e4e6509d84a04]

def area1 : Nat := 0x100800000000001009001

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F753

namespace Seven.GateStar.Bank

theorem r002130451 : AllLabels ⟨0,0,2⟩ ⟨1,3,0⟩ ⟨4,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs130F.fits Hubs451F.fits Hubs002N.sound Hubs130F.sound Hubs451F.sound false 2 Joint.F753.selected Joint.F753.complete

end Seven.GateStar.Bank
