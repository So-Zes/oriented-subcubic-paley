module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle13Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle13Joint1
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs242FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F13

def exteriorArea : Nat := (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10))))

theorem complete : Covered exteriorArea :=
  (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F13

namespace Seven.GateStar.Bank

theorem r001014242 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨2,4,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs242F.fits Hubs001N.sound Hubs014F.sound Hubs242F.sound true 2 Joint.F13.selected Joint.F13.complete

end Seven.GateStar.Bank
