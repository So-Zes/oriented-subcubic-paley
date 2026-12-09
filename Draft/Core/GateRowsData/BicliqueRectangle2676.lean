module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2676Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2676Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle2676Joint2
public import Draft.Core.GateRowsData.BicliqueRectangle2676Joint3
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs530FSound
public import Draft.Core.GateRowsData.Hubs555FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2676

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) ||| ((area6 ||| (area7 ||| area8)) ||| ((area9 ||| area10) ||| (area11 ||| area12))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5))).join ((checked6.join (checked7.join checked8)).join ((checked9.join checked10).join (checked11.join checked12))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨5,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨5,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2676

namespace Seven.GateStar.Bank

theorem r035530555 : AllLabels ⟨0,3,5⟩ ⟨5,3,0⟩ ⟨5,5,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs530F.fits Hubs555F.fits Hubs035N.sound Hubs530F.sound Hubs555F.sound false 2 Joint.F2676.selected Joint.F2676.complete

end Seven.GateStar.Bank
