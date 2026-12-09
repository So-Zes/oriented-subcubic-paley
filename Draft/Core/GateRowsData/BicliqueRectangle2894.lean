module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2894Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2894Joint1
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs152FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2894

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| (area7 ||| area8))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join (checked7.join checked8))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2894

namespace Seven.GateStar.Bank

theorem r114000152 : AllLabels ⟨1,1,4⟩ ⟨0,0,0⟩ ⟨1,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs000F.fits Hubs152F.fits Hubs114N.sound Hubs000F.sound Hubs152F.sound false 1 Joint.F2894.selected Joint.F2894.complete

end Seven.GateStar.Bank
