module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2619Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2619Joint1
public import Draft.Core.GateRowsData.BicliqueRectangle2619Joint2
public import Draft.Core.GateRowsData.BicliqueRectangle2619Joint3
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs353FSound
public import Draft.Core.GateRowsData.Hubs552FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2619

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| (((area7 ||| area8) ||| (area9 ||| area10)) ||| ((area11 ||| area12) ||| (area13 ||| area14))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join (((checked7.join checked8).join (checked9.join checked10)).join ((checked11.join checked12).join (checked13.join checked14))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2619

namespace Seven.GateStar.Bank

theorem r035353552 : AllLabels ⟨0,3,5⟩ ⟨3,5,3⟩ ⟨5,5,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs353F.fits Hubs552F.fits Hubs035N.sound Hubs353F.sound Hubs552F.sound true 1 Joint.F2619.selected Joint.F2619.complete

end Seven.GateStar.Bank
