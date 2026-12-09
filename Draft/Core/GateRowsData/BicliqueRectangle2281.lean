module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs121FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2281

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs030F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6830873a38b41c, 0x5fef26c200aa14, 0x5f4b2361005207, 0x34192359725c,
   0x5fcf167a1c801c, 0x34175ae5000e, 0x640d564200aa1a, 0x610c65c91c3a1c,
   0x690fa793210007, 0x341923acf20e, 0x67ed662a38b41c]

def area0 : Nat := 0x2a680000648fffc000fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,3,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,3,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2281

namespace Seven.GateStar.Bank

theorem r024030121 : AllLabels ⟨0,2,4⟩ ⟨0,3,0⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs030F.fits Hubs121F.fits Hubs024N.sound Hubs030F.sound Hubs121F.sound false 1 Joint.F2281.selected Joint.F2281.complete

end Seven.GateStar.Bank
