module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle379Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle379Joint1
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs521FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F379

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| (area9 ||| (area10 ||| area11))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join (checked9.join (checked10.join checked11))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F379

namespace Seven.GateStar.Bank

theorem r001140521 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨5,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs521F.fits Hubs001N.sound Hubs140F.sound Hubs521F.sound true 0 Joint.F379.selected Joint.F379.complete

end Seven.GateStar.Bank
