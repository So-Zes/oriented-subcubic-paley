module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs053FSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F202

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs053F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5ecc4581dc9214, 0x6812074b0c9422, 0x5ecce4a9f08a18, 0xcd9dce731914620c,
   0x654f14aa0c8a30, 0x68d2a6e250a80c, 0x66d1553a28c208, 0x67f0d74af11a11,
   0x664f14a994a604, 0x65eee4aa486221, 0x6812074a54f428, 0x5f2ee51a551422]

def area0 : Nat := 0x3fff9ffffffd76ffff777d7af

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F202

namespace Seven.GateStar.Bank

theorem r001053241 : AllLabels ⟨0,0,1⟩ ⟨0,5,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs053F.fits Hubs241F.fits Hubs001N.sound Hubs053F.sound Hubs241F.sound true 1 Joint.F202.selected Joint.F202.complete

end Seven.GateStar.Bank
