module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle712Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle712Joint1
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs151FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F712

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| ((area9 ||| area10) ||| (area11 ||| area12))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join ((checked9.join checked10).join (checked11.join checked12))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F712

namespace Seven.GateStar.Bank

theorem r002113151 : AllLabels ⟨0,0,2⟩ ⟨1,1,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs113F.fits Hubs151F.fits Hubs002N.sound Hubs113F.sound Hubs151F.sound false 2 Joint.F712.selected Joint.F712.complete

end Seven.GateStar.Bank
