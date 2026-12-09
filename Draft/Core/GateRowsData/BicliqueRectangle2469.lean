module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueRectangle2469Joint0
public import Draft.Core.GateRowsData.BicliqueRectangle2469Joint1
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs441FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # All three exterior stars of this biclique have compatible hub colours -/

namespace Seven.GateStar.Joint.F2469

def exteriorArea : Nat := (((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6))) ||| (((area7 ||| area8) ||| (area9 ||| area10)) ||| ((area11 ||| area12) ||| (area13 ||| area14))))

theorem complete : Covered exteriorArea :=
  (((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6))).join (((checked7.join checked8).join (checked9.join checked10)).join ((checked11.join checked12).join (checked13.join checked14))))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2469

namespace Seven.GateStar.Bank

theorem r034441454 : AllLabels ⟨0,3,4⟩ ⟨4,4,1⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs441F.fits Hubs454F.fits Hubs034N.sound Hubs441F.sound Hubs454F.sound true 2 Joint.F2469.selected Joint.F2469.complete

end Seven.GateStar.Bank
