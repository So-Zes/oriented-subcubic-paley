module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle226Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle226Joint1
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs152FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F226

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F226

namespace Seven.GateStar.Bank

theorem r001113152 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨1,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs152F.fits Hubs001N.sound Hubs113F.sound Hubs152F.sound true 1 Joint.F226.selected Joint.F226.complete

end Seven.GateStar.Bank
