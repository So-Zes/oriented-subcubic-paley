module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle385Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle385Joint1
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs141FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F385

def exteriorArea : Nat := ((((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| area6) ||| (area7 ||| (area8 ||| area9)))) ||| (((area10 ||| area11) ||| (area12 ||| (area13 ||| area14))) ||| ((area15 ||| (area16 ||| area17)) ||| (area18 ||| (area19 ||| area20)))))

theorem complete : Covered exteriorArea :=
  ((((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join checked6).join (checked7.join (checked8.join checked9)))).join (((checked10.join checked11).join (checked12.join (checked13.join checked14))).join ((checked15.join (checked16.join checked17)).join (checked18.join (checked19.join checked20)))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F385

namespace Seven.GateStar.Bank

theorem r001141124 : AllLabels ⟨0,0,1⟩ ⟨1,4,1⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs141F.fits Hubs124F.fits Hubs001N.sound Hubs141F.sound Hubs124F.sound true 2 Joint.F385.selected Joint.F385.complete

end Seven.GateStar.Bank
